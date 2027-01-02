/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.AdjointDet
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.RepresentationTheory.InvariantForm
public import Mathlib.Algebra.Lie.Killing
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.InvariantForm
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.FormStabilizer
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RingTheory.LocalRing.Card
import Mathlib.Algebra.CharZero.Infinite

/-!
# Comparing the parabolic subgroups with a given Levi subgroup

Let `G` be an affine group over a field `k` whose cotangent space at the identity is
finite-dimensional, as it is for `G` of finite type, and let `λ` be a cocharacter of `G`,
with parabolic subgroup `P(λ) = Z(λ) ⋉ U(λ)`. This file studies two functions of a rational point
`m` of the Levi subgroup `Z(λ)`:

`δ(m) = det(Ad(m) | Lie U(λ))`, which is `BialgHom.unipotentAdjointDet`, and
`Δ(m) = det(1 - Ad(m⁻¹) | Lie U(λ))`, which is `BialgHom.unipotentAdjointDetOneSubInv`.

Over a nonarchimedean local field, and if `U(λ)` is smooth, as it is for smooth `G`, `|δ|` is the
modulus character of `P(λ)`, and `|Δ(m)|` is the Jacobian of the map `n ↦ m⁻¹ n⁻¹ m n` on `U(λ)`,
which relates constant terms to orbital integrals. The determinants and the results of this file
need no smoothness.

Let `λ'` be a second cocharacter, and suppose that `g` conjugates `Z(λ)` to `Z(λ')`. Two cases are
of interest: `g = 1`, where `P(λ)` and `P(λ')` are parabolic subgroups with the same Levi subgroup,
and `λ = λ'`, where `g` represents an element of the relative Weyl group of `Z(λ)`. Suppose that `k`
has infinitely many units, and that the Lie algebra of `G` carries a bilinear form that is invariant
under the rational points of `G` and whose left radical lies in `Lie Z(λ)`. Then, for `δ'` and `Δ'`
formed with `λ'`,

`Δ'(g m g⁻¹) ^ 2 * δ'(g m g⁻¹) = Δ(m) ^ 2 * δ(m)`.

If `Δ(m)` is not zero, `δ'(g m g⁻¹) / δ(m)` is therefore a square. This remains true for every `m`,
although `Δ(m)` may vanish: `Δ(m λ(s))` is nonzero for all but finitely many `s`, and the ratio is
multiplicative in `m`.

Over a finite field both statements can fail, since invariance under the rational points is then a
weak condition. Let `𝔾ₘ` act on `𝔾ₐ` by `s ↦ s ^ 3` over `𝔽₃`, let `G = 𝔾ₘ ⋉ 𝔾ₐ`, and let `λ` be the
inclusion of `𝔾ₘ` and `λ' = λ⁻¹`. The rational points act on the Lie algebra by `diag(1, ±1)`, which
preserves a nondegenerate form. For `g = 1` and `m = λ(-1)` one has `δ(m) = -1` and `Δ(m) = 2`, but
`δ'(m) = Δ'(m) = 1`.

For a reductive group over a field of characteristic zero, which has infinitely many units, the
Killing form has the required property, since its radical is the centre of the Lie algebra. No
splitting is assumed.
For `GLₙ` the trace form of the standard representation can be used in every characteristic, as long
as `k` is infinite.

## Main definitions

* `BialgHom.unipotentAdjointDetOneSubInv`: the function `p ↦ det(1 - Ad(p⁻¹) | Lie U(λ))` on
  `P(λ)(k)`.

## Main results

* `BialgHom.unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet`: the displayed identity, over a
  field with infinitely many units.
* `BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate`: `Δ'(g m g⁻¹)` vanishes exactly
  when `Δ(m)` does.
* `BialgHom.finite_setOf_unipotentAdjointDetOneSubInv_mul_pointsHom_eq_zero`: `Δ(m λ(s))` vanishes
  for finitely many `s` only.
* `BialgHom.isSquare_unipotentAdjointDet_div`: `δ'(g m g⁻¹) / δ(m)` is a square.
* `TauCeti.reductiveCommHopfAlgProperty.unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet` and
  `TauCeti.reductiveCommHopfAlgProperty.isSquare_unipotentAdjointDet_div`: the case of a reductive
  group in characteristic zero.

## References

* R. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, in Clay Math. Proc.
  4 (2005), §7.
* P. Cartier, *Representations of `p`-adic groups: a survey*, in Proc. Sympos. Pure Math. 33.1
  (1979), §4.2.
* J. S. Milne, *Algebraic Groups* (2017), §13.d.
-/

public section

open Module TauCeti TauCeti.Cocharacter WithConv

universe u

namespace BialgHom

section Def

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The determinant `det(1 - Ad(p⁻¹) | Lie U(λ))`, for a rational point `p` of the dynamic parabolic
`P(λ)`. Over a field, and if the cotangent space of `G` at the identity is finite-dimensional, it
vanishes exactly when `Ad(p)` fixes a nonzero vector of `Lie U(λ)`; see
`BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff`. As for `LinearMap.det`, the value is `1` if
`Lie U(λ)` has no finite basis. -/
noncomputable def unipotentAdjointDetOneSubInv (p : parabolic R l) : R :=
  LinearMap.det (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p⁻¹))

/-- `unipotentAdjointDetOneSubInv` in terms of the adjoint representation
`TauCeti.HopfIdeal.stabilizerAdjointRepresentation` of the closed subgroup `U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_def (p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv p =
      LinearMap.det (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        ⟨(p : WithConv (H →ₐ[R] R))⁻¹,
          l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal (inv_mem p.property)⟩) :=
  (rfl)

/-- `det(1 - Ad(p⁻¹) | Lie U(λ))` is invariant under conjugation in `P(λ)`. -/
@[simp]
theorem unipotentAdjointDetOneSubInv_conj (q p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv (q * p * q⁻¹) = l.unipotentAdjointDetOneSubInv p := by
  let ρ := (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)).comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)
  have h : 1 - ρ (q * p * q⁻¹)⁻¹ = ρ q * (1 - ρ p⁻¹) * ρ q⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  -- the left side is the definition, with `ρ` unfolded
  calc LinearMap.det (1 - ρ (q * p * q⁻¹)⁻¹) = LinearMap.det (1 - ρ p⁻¹) := by
        rw [h, map_mul, map_mul, mul_right_comm, ← map_mul LinearMap.det, ← map_mul ρ,
          mul_inv_cancel, map_one, map_one, one_mul]

/-- `unipotentAdjointDet` as a determinant, for the form of the point used in
`unipotentAdjointDetOneSubInv`. -/
private theorem coe_unipotentAdjointDet_eq_det
    [Module.Free R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
    [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))] (p : parabolic R l) :
    (l.unipotentAdjointDet p : R) =
      LinearMap.det (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p)) := by
  have hp : Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p =
      ⟨p, l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p.property⟩ :=
    Subtype.ext (Subgroup.coe_inclusion _ p)
  rw [unipotentAdjointDet_apply, HopfIdeal.val_stabilizerAdjointDet_apply,
    LinearMap.projectiveDet_eq_det, hp]

/-- The determinants for `p⁻¹` and `p`:
`det(1 - Ad(p)) = (-1) ^ dim Lie U(λ) * det(Ad(p)) * det(1 - Ad(p⁻¹))` on `Lie U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_inv
    [Module.Free R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
    [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))] (p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv p⁻¹ =
      (-1) ^ Module.finrank R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) *
        l.unipotentAdjointDet p * l.unipotentAdjointDetOneSubInv p := by
  let ρ := (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)).comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)
  have h : 1 - ρ p⁻¹⁻¹ = (-1 : R) • (ρ p * (1 - ρ p⁻¹)) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel, map_one, inv_inv, mul_one]
    module
  rw [coe_unipotentAdjointDet_eq_det, mul_assoc]
  -- both sides are the definitions, with `ρ` unfolded
  calc LinearMap.det (1 - ρ p⁻¹⁻¹)
      _ = (-1) ^ Module.finrank R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) *
          (LinearMap.det (ρ p) * LinearMap.det (1 - ρ p⁻¹)) := by
        rw [h, LinearMap.det_smul, map_mul]

end Def

-- The shared universe is required by the description of `Lie U(λ)` by weights.
variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {l l' : H →ₐc[k] LaurentPolynomial k}

/-- The determinant `det(1 - Ad(p⁻¹) | Lie U(λ))` vanishes exactly when `Ad(p)` fixes a nonzero
vector of `Lie U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_eq_zero_iff {p : parabolic k l} :
    l.unipotentAdjointDetOneSubInv p = 0 ↔
      ∃ d ∈ l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k), d ≠ 0 ∧
        Derivation.adjointRepresentation k H k (p : WithConv (H →ₐ[k] k)) d = d := by
  have h (d : l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)) :
      d ∈ LinearMap.ker (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := k)
        (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p⁻¹)) ↔
      Derivation.adjointRepresentation k H k (p : WithConv (H →ₐ[k] k)) d = d := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm, map_inv,
      Representation.inv_apply_eq_iff, eq_comm, Subtype.ext_iff,
      HopfIdeal.coe_stabilizerAdjointRepresentation_apply, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply, Subgroup.coe_inclusion]
  rw [unipotentAdjointDetOneSubInv, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  simp only [h, Subtype.exists, ne_eq, ← ZeroMemClass.coe_eq_zero, exists_and_left, exists_prop]
  exact exists_congr fun d ↦ by tauto

section Transfer

attribute [local instance] Derivation.adjointComodule

/-- The sum of the positive weight spaces of `λ` on the Lie algebra of `G` is `Lie U(λ)`. -/
private theorem map_weightFiltration_one (l : H →ₐc[k] LaurentPolynomial k) :
    (l.weightFiltration (Dual k (Bialgebra.CotangentSpace k H)) 1).map
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
      (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule := by
  rw [l.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule, weightFiltration_def]
  simp only [l.adjointWeightSpace_eq_cocharacterWeightSpace, ge_iff_le, Int.lt_iff_add_one_le,
    zero_add]

/-- `P(λ)` preserves the sum of the positive weight spaces of `λ` on the Lie algebra of `G`. -/
private theorem basePointsRepresentation_mem_weightFiltration {p : WithConv (H →ₐ[k] k)}
    (hp : p ∈ parabolic k l) :
    ∀ x ∈ l.weightFiltration (Dual k (Bialgebra.CotangentSpace k H)) 1,
      Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H)) p x ∈
        l.weightFiltration (Dual k (Bialgebra.CotangentSpace k H)) 1 := fun _ hx ↦
  (l.map_weightFiltration_basePointsRepresentation_of_mem_parabolic _ hp 1).le
    (Submodule.mem_map_of_mem hx)

/-- The sum of the positive weight spaces in the cotangent-dual model of the Lie algebra, with the
adjoint action of `P(λ)`, is isomorphic to `Lie U(λ)`. -/
private theorem exists_conj_restrict_eq (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ e : l.weightFiltration (Dual k (Bialgebra.CotangentSpace k H)) 1 ≃ₗ[k]
        l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k), ∀ p : parabolic k l,
      e.conj ((Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H))
        (p : WithConv (H →ₐ[k] k))).restrict
          (basePointsRepresentation_mem_weightFiltration p.property)) =
        l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := k)
          (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p) := by
  let e := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).ofSubmodules _
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule (map_weightFiltration_one l)
  refine ⟨e, fun p ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have he (y) : (e y : Derivation k H (Bialgebra.CounitAlgebra k H k)) =
    Derivation.cotangentLinearEquiv (B := k) y.val :=
    LinearEquiv.ofSubmodules_apply _ _ y
  rw [he, LinearMap.restrict_apply, Derivation.cotangentLinearEquiv_basePointsRepresentation,
    HopfIdeal.coe_stabilizerAdjointRepresentation_apply, he, Algebra.ofId_self, AlgHom.mapValue_id,
    MonoidHom.id_apply, Subgroup.coe_inclusion]

/-- `unipotentAdjointDet` in the cotangent-dual model of the Lie algebra. -/
private theorem det_restrict_basePointsRepresentation (p : parabolic k l) :
    LinearMap.det ((Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H))
        (p : WithConv (H →ₐ[k] k))).restrict
          (basePointsRepresentation_mem_weightFiltration p.property)) =
      (l.unipotentAdjointDet p : k) := by
  obtain ⟨e, he⟩ := exists_conj_restrict_eq l
  rw [← LinearMap.det_conj' _ e, he, coe_unipotentAdjointDet_eq_det]

/-- `unipotentAdjointDetOneSubInv` in the cotangent-dual model of the Lie algebra. -/
private theorem det_one_sub_restrict_basePointsRepresentation (p : parabolic k l) :
    LinearMap.det (1 - (Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H))
        ((p⁻¹ : parabolic k l) : WithConv (H →ₐ[k] k))).restrict
          (basePointsRepresentation_mem_weightFiltration (p⁻¹).property)) =
      l.unipotentAdjointDetOneSubInv p := by
  obtain ⟨e, he⟩ := exists_conj_restrict_eq l
  rw [← LinearMap.det_conj' _ e]
  refine congrArg LinearMap.det ((map_sub e.conj _ _).trans ?_)
  rw [he, Module.End.one_eq_id, e.conj_id, Module.End.one_eq_id]

/-- The Lie algebra of `Z(λ)` is the weight-zero space of `λ` on the Lie algebra of `G`. -/
private theorem mem_cocharacterWeightSpace_zero_iff (l : H →ₐc[k] LaurentPolynomial k)
    (x : Dual k (Bialgebra.CotangentSpace k H)) :
    x ∈ l.cocharacterWeightSpace (Dual k (Bialgebra.CotangentSpace k H)) 0 ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈
        (leviDefiningHopfIdeal l).lieSubalgebra (B := k) := by
  rw [← LieSubalgebra.mem_toSubmodule, l.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule,
    l.adjointWeightSpace_eq_cocharacterWeightSpace]
  exact (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective.mem_set_image.symm

/-- If `Z(λ')` is the `g`-conjugate of `Z(λ)`, then `Ad(g)` carries `Lie Z(λ)` to `Lie Z(λ')`. -/
private theorem map_cocharacterWeightSpace_zero {g : WithConv (H →ₐ[k] k)}
    (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l') :
    (l.cocharacterWeightSpace (Dual k (Bialgebra.CotangentSpace k H)) 0).map
      (Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H)) g) =
        l'.cocharacterWeightSpace (Dual k (Bialgebra.CotangentSpace k H)) 0 := by
  have hAd {l l' : H →ₐc[k] LaurentPolynomial k} {g : WithConv (H →ₐ[k] k)}
      (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l') :
      ∀ x ∈ l.cocharacterWeightSpace (Dual k (Bialgebra.CotangentSpace k H)) 0,
        Comodule.basePointsRepresentation (Dual k (Bialgebra.CotangentSpace k H)) g x ∈
          l'.cocharacterWeightSpace (Dual k (Bialgebra.CotangentSpace k H)) 0 := fun x hx ↦ by
    rw [mem_cocharacterWeightSpace_zero_iff] at hx ⊢
    have h := HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra (B := k) hg.ge hx
    rw [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h
    exact (Derivation.cotangentLinearEquiv_basePointsRepresentation g x).symm ▸ h
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hAd hg)) fun x hx ↦
    ⟨_, hAd (g := g⁻¹) ?_ x hx, Representation.self_inv_apply _ g x⟩
  rw [← hg, HopfIdeal.conjugate_inv_conjugate]

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- If `Z(λ')` is the `g`-conjugate of `Z(λ)`, conjugation by `g` carries the rational points of
`Z(λ)` to points of `Z(λ')`. -/
private theorem conj_mem_levi {g x : WithConv (H →ₐ[k] k)}
    (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l') (hx : x ∈ levi k l) :
    g * x * g⁻¹ ∈ levi k l' := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    (conj_mem_levi_iff_of_conjugate_leviDefiningHopfIdeal_eq hg).mpr hx

/-- **Comparison of parabolic subgroups with conjugate Levi subgroups.** Suppose that `k` has
infinitely many units, and let the Lie algebra of `G` carry a bilinear form that is invariant under
the rational points of `G` and whose left radical lies in `Lie Z(λ)`. Let `g` conjugate the Levi
subgroup `Z(λ)` to `Z(λ')`, and let `m ∈ Z(λ)(k)` and `m' = g m g⁻¹`. Write
`Δ(m) = det(1 - Ad(m⁻¹) | Lie U(λ))` and `δ(m) = det(Ad(m) | Lie U(λ))`, and `Δ'`, `δ'` for the same
functions of `λ'`. Then `Δ'(m')² δ'(m') = Δ(m)² δ(m)`. -/
theorem unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet [Infinite kˣ]
    {B : LinearMap.BilinForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    (hB : Representation.IsInvariantForm (Derivation.adjointRepresentation k H k) B)
    (hker : LinearMap.ker B ≤ ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule)
    {g : WithConv (H →ₐ[k] k)}
    (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
    {m : parabolic k l} {m' : parabolic k l'} (hm : (m : WithConv (H →ₐ[k] k)) ∈ levi k l)
    (hgm : (m' : WithConv (H →ₐ[k] k)) = g * m * g⁻¹) :
    l'.unipotentAdjointDetOneSubInv m' ^ 2 * (l'.unipotentAdjointDet m' : k) =
      l.unipotentAdjointDetOneSubInv m ^ 2 * (l.unipotentAdjointDet m : k) := by
  let e := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
  have hB' : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H)
      (Dual k (Bialgebra.CotangentSpace k H))) (B.compl₁₂ e.toLinearMap e.toLinearMap) :=
    Representation.isInvariantForm_iff.mpr fun g x y ↦ by
      simpa [e, Derivation.cotangentLinearEquiv_basePointsRepresentation] using
        hB.apply g (e x) (e y)
  have hm' : (m' : WithConv (H →ₐ[k] k)) ∈ levi k l' :=
    hgm ▸ conj_mem_levi hg hm
  have h := det_restrict_mul_det_one_sub_restrict_sq (m := ((m⁻¹ : parabolic k l) : _))
    (m' := ((m'⁻¹ : parabolic k l') : _)) hB'
    (fun x hx ↦ (mem_cocharacterWeightSpace_zero_iff l x).mpr <| hker <|
      LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
        simpa [e] using congr($(LinearMap.mem_ker.mp hx) (e.symm y)))
    (map_cocharacterWeightSpace_zero hg)
    (inv_mem hm) (inv_mem hm') (by
      rw [Subgroup.coe_inv, Subgroup.coe_inv, hgm]
      group)
    (basePointsRepresentation_mem_weightFiltration (m⁻¹).property)
    (basePointsRepresentation_mem_weightFiltration (m'⁻¹).property)
  rw [det_restrict_basePointsRepresentation, det_restrict_basePointsRepresentation,
    det_one_sub_restrict_basePointsRepresentation,
    det_one_sub_restrict_basePointsRepresentation, map_inv, map_inv, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val] at h
  field_simp at h
  linear_combination h

/-- Under the hypotheses of `BialgHom.unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet`, the
determinant `det(1 - Ad(g m⁻¹ g⁻¹) | Lie U(λ'))` vanishes exactly when `det(1 - Ad(m⁻¹) | Lie U(λ))`
does. -/
theorem unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate [Infinite kˣ]
    {B : LinearMap.BilinForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    (hB : Representation.IsInvariantForm (Derivation.adjointRepresentation k H k) B)
    (hker : LinearMap.ker B ≤ ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule)
    {g : WithConv (H →ₐ[k] k)}
    (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
    {m : parabolic k l} {m' : parabolic k l'} (hm : (m : WithConv (H →ₐ[k] k)) ∈ levi k l)
    (hgm : (m' : WithConv (H →ₐ[k] k)) = g * m * g⁻¹) :
    l'.unipotentAdjointDetOneSubInv m' = 0 ↔ l.unipotentAdjointDetOneSubInv m = 0 := by
  have h := unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet hB hker hg hm hgm
  simpa using congr($h = 0)

/-- For a rational point `p` of `P(λ)`, the function `s ↦ det(1 - Ad((p λ(s))⁻¹) | Lie U(λ))` has
finitely many zeros. -/
theorem finite_setOf_unipotentAdjointDetOneSubInv_mul_pointsHom_eq_zero (p : parabolic k l) :
    {s : kˣ | l.unipotentAdjointDetOneSubInv
      (p * ⟨pointsHom k l s, levi_le_parabolic (pointsHom_mem_levi s)⟩) = 0}.Finite := by
  refine (finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self
    (V := Dual k (Bialgebra.CotangentSpace k H)) l p).subset fun s hs ↦ ?_
  obtain ⟨d, hd, hd₀, hfix⟩ := unipotentAdjointDetOneSubInv_eq_zero_iff.mp hs
  rw [← LieSubalgebra.mem_toSubmodule, ← map_weightFiltration_one] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  refine ⟨x, hx, fun h ↦ hd₀ (by simp [h]),
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective ?_⟩
  exact (Derivation.cotangentLinearEquiv_basePointsRepresentation _ x).trans hfix

/-- **The ratio of the adjoint determinants is a square.** Suppose that `k` has infinitely many
units and that the Lie algebra of `G` carries an invariant bilinear form whose left radical lies in
`Lie Z(λ)`. If `g` conjugates `Z(λ)` to `Z(λ')` and `m` is a rational point of `Z(λ)`, then
`det(Ad(g m g⁻¹) | Lie U(λ'))` is a square times `det(Ad(m) | Lie U(λ))`. -/
theorem isSquare_unipotentAdjointDet_div [Infinite kˣ]
    {B : LinearMap.BilinForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    (hB : Representation.IsInvariantForm (Derivation.adjointRepresentation k H k) B)
    (hker : LinearMap.ker B ≤ ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule)
    {g : WithConv (H →ₐ[k] k)}
    (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
    {m : parabolic k l} {m' : parabolic k l'} (hm : (m : WithConv (H →ₐ[k] k)) ∈ levi k l)
    (hgm : (m' : WithConv (H →ₐ[k] k)) = g * m * g⁻¹) :
    IsSquare (l'.unipotentAdjointDet m' / l.unipotentAdjointDet m) := by
  -- at points where `Δ` does not vanish, the ratio is a square by the comparison
  have key {m : parabolic k l} {m' : parabolic k l'} (hm : (m : WithConv (H →ₐ[k] k)) ∈ levi k l)
      (hgm : (m' : WithConv (H →ₐ[k] k)) = g * m * g⁻¹)
      (h₀ : l.unipotentAdjointDetOneSubInv m ≠ 0) :
      IsSquare (l'.unipotentAdjointDet m' / l.unipotentAdjointDet m) := by
    have h := unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet hB hker hg hm hgm
    have h₁ := mt (unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate hB hker hg hm hgm).mp h₀
    refine ⟨Units.mk0 _ h₀ / Units.mk0 _ h₁, Units.ext ?_⟩
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
    field_simp
    linear_combination h
  -- choose `s` such that it does not vanish at `m λ(s)` and at `λ(s)`
  obtain ⟨s, hs⟩ := ((finite_setOf_unipotentAdjointDetOneSubInv_mul_pointsHom_eq_zero m).union
    (finite_setOf_unipotentAdjointDetOneSubInv_mul_pointsHom_eq_zero
      (1 : parabolic k l))).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, one_mul] at hs
  let z : parabolic k l := ⟨pointsHom k l s, levi_le_parabolic (pointsHom_mem_levi s)⟩
  have hz : (z : WithConv (H →ₐ[k] k)) ∈ levi k l := pointsHom_mem_levi s
  let z' : parabolic k l' := ⟨g * z * g⁻¹, levi_le_parabolic (conj_mem_levi hg hz)⟩
  have h := (key (mul_mem hm hz) (m' := m' * z') (by simp [z', z, hgm, mul_assoc]) hs.left).div
    (key hz (m' := z') rfl hs.right)
  rwa [map_mul, map_mul, mul_div_mul_comm, mul_div_cancel_right] at h

end Transfer

end BialgHom

namespace TauCeti.reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- For a reductive group over a field of characteristic zero, the radical of the Killing form lies
in the Lie algebra of the centralizer of every cocharacter. -/
theorem ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k H) (l : H.obj →ₐc[k] LaurentPolynomial k) :
    LinearMap.ker (killingForm k (Derivation k H.obj (Bialgebra.CounitAlgebra k H.obj k))) ≤
      ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule := by
  have := hH.hasCentralRadical_lieAlgebra
  intro x hx
  have hx' : x ∈ LieAlgebra.center k (Derivation k H.obj (Bialgebra.CounitAlgebra k H.obj k)) := by
    rw [← killingCompl_top_eq_center]
    exact (LieIdeal.coe_killingCompl_top k _).ge hx
  rw [l.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace, Module.End.mem_eigenspace_iff, zero_smul]
  exact (LieModule.mem_maxTrivSubmodule _ _ _ x).mp hx' _

variable (hH : reductiveCommHopfAlgProperty k H) {l l' : H.obj →ₐc[k] LaurentPolynomial k}
  {g : WithConv (H.obj →ₐ[k] k)}
  (hg : (leviDefiningHopfIdeal l).conjugate g = leviDefiningHopfIdeal l')
  {m : parabolic k l} {m' : parabolic k l'} (hm : (m : WithConv (H.obj →ₐ[k] k)) ∈ levi k l)
  (hgm : (m' : WithConv (H.obj →ₐ[k] k)) = g * m * g⁻¹)
include hH hg hm hgm

/-- **Comparison of parabolic subgroups with conjugate Levi subgroups**, for a reductive group over
a field of characteristic zero. See
`BialgHom.unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet`. -/
theorem unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet :
    l'.unipotentAdjointDetOneSubInv m' ^ 2 * (l'.unipotentAdjointDet m' : k) =
      l.unipotentAdjointDetOneSubInv m ^ 2 * (l.unipotentAdjointDet m : k) :=
  BialgHom.unipotentAdjointDetOneSubInv_sq_mul_unipotentAdjointDet
    (Derivation.isInvariantForm_killingForm k H.obj)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm

/-- The determinants `det(1 - Ad(g m⁻¹ g⁻¹) | Lie U(λ'))` and `det(1 - Ad(m⁻¹) | Lie U(λ))` vanish
together, for a reductive group over a field of characteristic zero. See
`BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate`. -/
theorem unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate :
    l'.unipotentAdjointDetOneSubInv m' = 0 ↔ l.unipotentAdjointDetOneSubInv m = 0 :=
  BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff_of_conjugate
    (Derivation.isInvariantForm_killingForm k H.obj)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm

/-- **The ratio of the adjoint determinants is a square**, for a reductive group over a field of
characteristic zero. See `BialgHom.isSquare_unipotentAdjointDet_div`. -/
theorem isSquare_unipotentAdjointDet_div :
    IsSquare (l'.unipotentAdjointDet m' / l.unipotentAdjointDet m) :=
  BialgHom.isSquare_unipotentAdjointDet_div (Derivation.isInvariantForm_killingForm k H.obj)
    (hH.ker_killingForm_le_lieSubalgebra_leviDefiningHopfIdeal l) hg hm hgm

end TauCeti.reductiveCommHopfAlgProperty
