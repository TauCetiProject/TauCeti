/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FirstOrderPoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Algebroid.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Symmetries of a connection over automorphisms of the coefficients

Let `G = Spec H` be an affine group over `R`, let `D` be an `R`-derivation of a commutative
`R`-algebra `B` and let `D + A` be a connection on the trivial `G`-torsor over `B`. The group
`G(B) ⋊ Aut_R(B)` contains the pairs `(g, σ)` in which `σ` commutes with `D`, and these act on
connections by `(g, σ) • A = gauge g (σ A)`. The stabilizer of `A`,
`Derivation.isomonodromyGroup D A`, is the group whose Lie algebra is the isomonodromy algebroid of
`TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Algebroid.Basic`: over the dual numbers,
`(1 + ε X, 1 + ε ∂)` stabilizes `A` exactly when `(X, ∂)` belongs to the algebroid
(`Derivation.mk_dualNumberPoint_toDualNumberAut_mem_isomonodromyGroup_iff`).

More generally, for `s ∈ B` of square zero the pair `z = (X, ∂)` gives the first-order element
`1 + s z = (1 + s X, 1 + s ∂)` of `G(B) ⋊ Aut_R(B)`.

## Arrows of the gauge groupoid

A symmetry `(g, σ)` of `D + A` gives an arrow `A ⟶ σ A` of the gauge groupoid, with label `g⁻¹`.
The arrow of a second symmetry `(h, τ)` also starts at `A`, and it has to be transported by `σ`
before it can follow the first one; the transported arrow `σ A ⟶ σ τ A` has the label `σ(h)⁻¹`
(`Derivation.symmetryHom`). Consecutive arrows then compose to the arrow of the product, and the
four consecutive steps `u`, `v`, `u⁻¹`, `v⁻¹` compose to the arrow of the commutator `⁅u, v⁆`.

## Main definitions

* `AlgEquiv.mapValueMulAut`: the action of `Aut_R(B)` on `G(B)`.
* `Derivation.isomonodromyGroup D A`: the group of symmetries of `D + A`.
* `Derivation.symmetryHom`: the arrows of the gauge groupoid given by symmetries.
* `Derivation.firstOrderPair s hs z hz`: the first-order element `1 + s z`.

## Main results

* `Derivation.gauge_symmetryHom_comp`, `Derivation.gauge_symmetryHom_commutatorElement`: composites
  of arrows correspond to products, and the commutator path to the commutator.
* `Derivation.firstOrderPair_add`: sums of pairs go to products.
* `Derivation.firstOrderPair_mem_isomonodromyGroup_iff`: when `1 + s z` is a symmetry.
* `Derivation.mk_dualNumberPoint_toDualNumberAut_mem_isomonodromyGroup_iff`: the isomonodromy
  algebroid is the Lie algebra of the group of symmetries.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.3, the
  action groupoid (4.5) and Lemmas 4.3.1 and 4.3.2.
-/

public section

open CategoryTheory TauCeti LieAlgebra WithConv TrivSqZeroExt DualNumber
open scoped commutatorElement

/-- The automorphism group of a commutative `R`-algebra `B` acts on the group of `B`-valued points
by group automorphisms, through the values. -/
noncomputable def AlgEquiv.mapValueMulAut (R H B : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring B] [Algebra R B] :
    (B ≃ₐ[R] B) →* MulAut (WithConv (H →ₐ[R] B)) where
  toFun σ := σ.mapValueMulEquiv
  map_one' := by
    ext g : 1
    exact ofConv_injective (AlgHom.ext fun a ↦ by simp)
  map_mul' σ τ := by
    ext g : 1
    exact ofConv_injective (AlgHom.ext fun a ↦ by simp)

@[simp]
theorem AlgEquiv.mapValueMulAut_apply_apply {R H B : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring B] [Algebra R B] (σ : B ≃ₐ[R] B) (g : WithConv (H →ₐ[R] B)) :
    AlgEquiv.mapValueMulAut R H B σ g = AlgHom.mapValue (σ : B →ₐ[R] B) g :=
  σ.mapValueMulEquiv_apply g

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/-! ### The symmetries of a connection -/

section Symmetry

variable (D : Derivation R B B) (A : Derivation R H (Bialgebra.CounitAlgebra R H B))

/-- For automorphisms `σ` of `B` that commute with `D`, the formula `(g, σ) • A = gauge g (σ A)` is
compatible with the product of the semidirect product `G(B) ⋊ Aut_R(B)`. -/
theorem pointGauge_left_mul_mapValue_right
    {u v : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : ∀ b, D (u.right b) = u.right (D b)) :
    D.pointGauge (u * v).left (mapValue ((u * v).right : B →ₐ[R] B) A) =
      D.pointGauge u.left (mapValue (u.right : B →ₐ[R] B)
        (D.pointGauge v.left (mapValue (v.right : B →ₐ[R] B) A))) := by
  rw [mapValue_pointGauge D (u.right : B →ₐ[R] B) D hu, ← pointGauge_mul, mapValue_mapValue,
    SemidirectProduct.mul_left, AlgEquiv.mapValueMulAut_apply_apply]
  -- The coercion of `σ * τ` to an algebra homomorphism is the composite of the coercions.
  rfl

/-- **The symmetries of a connection** over automorphisms of the coefficient algebra: the pairs
`(g, σ)` of a point `g ∈ G(B)` and an automorphism `σ` of `B` that commutes with `D` such that
`gauge g (σ A) = A`. -/
def isomonodromyGroup :
    Subgroup (WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)) where
  carrier := {u | (∀ b, D (u.right b) = u.right (D b)) ∧
    D.pointGauge u.left (mapValue (u.right : B →ₐ[R] B) A) = A}
  one_mem' := ⟨fun _ ↦ rfl, by
    rw [SemidirectProduct.one_left, pointGauge_one, SemidirectProduct.one_right]
    exact DFunLike.congr_fun mapValue_id A⟩
  mul_mem' {u v} hu hv := ⟨fun b ↦ by simp [hu.1, hv.1], by
    rw [pointGauge_left_mul_mapValue_right D A hu.1, hv.2, hu.2]⟩
  inv_mem' {u} hu := by
    have h (b : B) : D (u⁻¹.right b) = u⁻¹.right (D b) := by
      apply u.right.injective
      rw [← hu.1, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, SemidirectProduct.inv_right,
        mul_inv_cancel, AlgEquiv.one_apply, AlgEquiv.one_apply]
    refine ⟨h, ?_⟩
    nth_rw 1 [← hu.2]
    rw [← pointGauge_left_mul_mapValue_right D A h, inv_mul_cancel, SemidirectProduct.one_left,
      pointGauge_one, SemidirectProduct.one_right]
    exact DFunLike.congr_fun mapValue_id A

variable {D A}

/-- Membership in the group of symmetries of `D + A`. -/
theorem mem_isomonodromyGroup_iff
    {u : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)} :
    u ∈ isomonodromyGroup D A ↔ (∀ b, D (u.right b) = u.right (D b)) ∧
      D.pointGauge u.left (mapValue (u.right : B →ₐ[R] B) A) = A :=
  Iff.rfl

/-- A symmetry `(g, σ)` of `D + A` identifies the connection `σ A` with `A`: `gauge g⁻¹ A = σ A`. -/
theorem pointGauge_inv_left_of_mem_isomonodromyGroup
    {u : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : u ∈ isomonodromyGroup D A) :
    D.pointGauge u.left⁻¹ A = mapValue (u.right : B →ₐ[R] B) A := by
  nth_rw 1 [← (mem_isomonodromyGroup_iff.mp hu).2]
  exact pointGauge_inv_pointGauge D _ _

/-- **The arrow of a symmetry, transported by another one.** For symmetries `u` and `v = (h, τ)` of
`D + A` with `u = (g, σ)`, the arrow `σ A ⟶ σ τ A` of the gauge groupoid with label `σ(h)⁻¹`. For
`u = 1` this is the arrow `A ⟶ τ A` with label `h⁻¹`. -/
noncomputable def symmetryHom
    {u v : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : u ∈ isomonodromyGroup D A) (hv : v ∈ isomonodromyGroup D A) :
    GaugeGroupoid.objEquiv D (mapValue (u.right : B →ₐ[R] B) A) ⟶
      GaugeGroupoid.objEquiv D (mapValue ((u * v).right : B →ₐ[R] B) A) :=
  GaugeGroupoid.homMk (AlgHom.mapValue (u.right : B →ₐ[R] B) v.left⁻¹) <| by
    rw [← mapValue_pointGauge D (u.right : B →ₐ[R] B) D (mem_isomonodromyGroup_iff.mp hu).1,
      pointGauge_inv_left_of_mem_isomonodromyGroup hv, mapValue_mapValue]
    -- The coercion of `σ * τ` to an algebra homomorphism is the composite of the coercions.
    rfl

@[simp]
theorem gauge_symmetryHom
    {u v : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : u ∈ isomonodromyGroup D A) (hv : v ∈ isomonodromyGroup D A) :
    GaugeGroupoid.gauge (symmetryHom hu hv) =
      AlgHom.mapValue (u.right : B →ₐ[R] B) v.left⁻¹ :=
  GaugeGroupoid.gauge_homMk _ _

/-- The label of the arrow `σ A ⟶ σ τ A` as a quotient of the labels of `σ A ⟶ A` and
`σ τ A ⟶ A`. -/
theorem gauge_symmetryHom_eq_inv_mul
    {u v : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : u ∈ isomonodromyGroup D A) (hv : v ∈ isomonodromyGroup D A) :
    GaugeGroupoid.gauge (symmetryHom hu hv) = (u * v).left⁻¹ * u.left := by
  rw [gauge_symmetryHom, SemidirectProduct.mul_left, mul_inv_rev, inv_mul_cancel_right,
    AlgEquiv.mapValueMulAut_apply_apply, map_inv]

/-- **Consecutive arrows of symmetries correspond to products**: the arrows of `v` and `w`,
transported to `σ A` and `σ τ A`, compose to the arrow of `v * w`. -/
theorem gauge_symmetryHom_comp
    {u v w : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hu : u ∈ isomonodromyGroup D A) (hv : v ∈ isomonodromyGroup D A)
    (hw : w ∈ isomonodromyGroup D A) :
    GaugeGroupoid.gauge (symmetryHom hu hv ≫ symmetryHom (mul_mem hu hv) hw) =
      GaugeGroupoid.gauge (symmetryHom hu (mul_mem hv hw)) := by
  simp only [GaugeGroupoid.gauge_comp, gauge_symmetryHom_eq_inv_mul, mul_assoc,
    mul_inv_cancel_left]

/-- **The commutator path.** For symmetries `u` and `v` of `D + A`, the composite of the consecutive
arrows of `u`, `v`, `u⁻¹` and `v⁻¹`, each transported to the target of the preceding one, has the
label of the arrow of the commutator `⁅u, v⁆`. The path starts at `ρ A`, for a symmetry `(k, ρ)`;
for `(k, ρ) = 1` it starts at `A`. -/
theorem gauge_symmetryHom_commutatorElement
    {w u v : WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B)}
    (hw : w ∈ isomonodromyGroup D A) (hu : u ∈ isomonodromyGroup D A)
    (hv : v ∈ isomonodromyGroup D A) :
    GaugeGroupoid.gauge (symmetryHom hw hu ≫ symmetryHom (mul_mem hw hu) hv ≫
        symmetryHom (mul_mem (mul_mem hw hu) hv) (inv_mem hu) ≫
          symmetryHom (mul_mem (mul_mem (mul_mem hw hu) hv) (inv_mem hu)) (inv_mem hv)) =
      AlgHom.mapValue (w.right : B →ₐ[R] B) ⁅u, v⁆.left⁻¹ := by
  rw [commutatorElement_def, ← gauge_symmetryHom hw
    (mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv))]
  simp only [GaugeGroupoid.gauge_comp, gauge_symmetryHom_eq_inv_mul, mul_assoc,
    mul_inv_cancel_left]

end Symmetry

/-! ### First-order pairs -/

section FirstOrder

/-- **The first-order pair** `1 + s (X, ∂) = (1 + s X, 1 + s ∂)` in `G(B) ⋊ Aut_R(B)`, for `s ∈ B`
of square zero with `s * ∂ s = 0`. -/
noncomputable def firstOrderPair (s : B) (hs : s * s = 0)
    (z : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B)
    (hz : s * z.right s = 0) :
    WithConv (H →ₐ[R] B) ⋊[AlgEquiv.mapValueMulAut R H B] (B ≃ₐ[R] B) :=
  ⟨firstOrderPoint s hs z.left, firstOrderAut s hs z.right hz⟩

variable {s : B} (hs : s * s = 0)
  (z w : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B)

@[simp]
theorem firstOrderPair_left (hz : s * z.right s = 0) :
    (firstOrderPair s hs z hz).left = firstOrderPoint s hs z.left :=
  (rfl)

@[simp]
theorem firstOrderPair_right (hz : s * z.right s = 0) :
    (firstOrderPair s hs z hz).right = firstOrderAut s hs z.right hz :=
  (rfl)

/-- The first-order pair of `0` is the identity. -/
theorem firstOrderPair_zero :
    firstOrderPair s hs (0 : _ ⋊⁅tangentLieHom R H B⁆ _) (by simp) = 1 :=
  SemidirectProduct.ext (firstOrderPoint_zero s hs) (firstOrderAut_zero s hs)

/-- Sums of pairs go to products: `1 + s (z + w) = (1 + s z) (1 + s w)`. -/
theorem firstOrderPair_add (hz : s * z.right s = 0) (hw : s * w.right s = 0) :
    firstOrderPair s hs (z + w) (by simp [mul_add, hz, hw]) =
      firstOrderPair s hs z hz * firstOrderPair s hs w hw := by
  refine SemidirectProduct.ext ?_ (firstOrderAut_add s hs z.right w.right hz hw)
  have h : firstOrderAut s hs z.right hz s = s := by simp [hz]
  simp only [SemidirectProduct.mul_left, firstOrderPair_left, firstOrderPair_right,
    AlgEquiv.mapValueMulAut_apply_apply, mapValue_firstOrderPoint, AlgEquiv.coe_toAlgHom, h,
    mapValue_firstOrderAut, SemiDirectSum.add_eq_mk, firstOrderPoint_add, firstOrderPoint_smul, hs,
    firstOrderPoint_zero_left, mul_one]

/-- The first-order pair of `-z` is the inverse of that of `z`. -/
theorem firstOrderPair_neg (hz : s * z.right s = 0) :
    firstOrderPair s hs (-z) (by simp [hz]) = (firstOrderPair s hs z hz)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← firstOrderPair_add]
  simp only [neg_add_cancel, firstOrderPair_zero]

/-- **First-order symmetries of a connection.** Let `D s = 0`. The pair `1 + s (X, ∂)` is a symmetry
of `D + A` exactly when `s` kills the obstructions `⁅∂, D⁆` and `∂A - ∇_ad X` to membership of
`(X, ∂)` in the isomonodromy algebroid. -/
theorem firstOrderPair_mem_isomonodromyGroup_iff {D : Derivation R B B} (hD : D s = 0)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hz : s * z.right s = 0) :
    firstOrderPair s hs z hz ∈ isomonodromyGroup D A ↔
      (∀ b, s * ⁅z.right, D⁆ b = 0) ∧
        s • z.right.tangentDeriv A = s • D.adConnection A z.left := by
  have hsA : s • D.adConnection (A + s • z.right.tangentDeriv A) z.left =
      s • D.adConnection A z.left := by
    rw [adConnection_apply, adConnection_apply, add_lie, smul_lie, ← add_assoc,
      smul_add _ _ (s • _), smul_smul, hs, zero_smul, add_zero]
  rw [mem_isomonodromyGroup_iff, firstOrderPair_right, firstOrderPair_left,
    ← firstOrderAut_comm_iff s hs hD z.right hz, mapValue_firstOrderAut,
    pointGauge_firstOrderPoint s hs D (by rw [hD, mul_zero]), hsA, hD, zero_smul, add_zero,
    add_sub_assoc, add_eq_left, sub_eq_zero]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- The first-order pairs of an element of the isomonodromy algebroid are symmetries. -/
theorem firstOrderPair_mem_isomonodromyGroup {D : Derivation R B B} (hD : D s = 0)
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hzA : z ∈ isomonodromyAlgebroid D A)
    (hz : s * z.right s = 0) : firstOrderPair s hs z hz ∈ isomonodromyGroup D A := by
  obtain ⟨h, h'⟩ := mem_isomonodromyAlgebroid_iff.mp hzA
  exact (firstOrderPair_mem_isomonodromyGroup_iff hs z hD hz).mpr ⟨by simp [h], by rw [h']⟩

/-- **The Lie algebra of the group of symmetries.** Over the dual numbers `B[ε]`, with `D` extended
coefficientwise, the pair `(1 + ε X, 1 + ε ∂)` is a symmetry of the connection `D + A` exactly when
`(X, ∂)` belongs to the isomonodromy algebroid. -/
theorem mk_dualNumberPoint_toDualNumberAut_mem_isomonodromyGroup_iff {D : Derivation R B B}
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    (⟨z.left.dualNumberPoint, z.right.toDualNumberAut⟩ :
        WithConv (H →ₐ[R] B[ε]) ⋊[AlgEquiv.mapValueMulAut R H B[ε]] (B[ε] ≃ₐ[R] B[ε])) ∈
      isomonodromyGroup D.mapCoeffsToDualNumber (mapValue (inlAlgHom R B B) A) ↔
        z ∈ isomonodromyAlgebroid D A := by
  rw [mem_isomonodromyGroup_iff, mem_isomonodromyAlgebroid_iff,
    mapValue_toDualNumberAut_mapValue_inlAlgHom,
    pointGauge_dualNumberPoint_dualNumberTangentEquiv, ← dualNumberTangentEquiv_mk_zero,
    dualNumberTangentEquiv.injective.eq_iff, Prod.mk.injEq, sub_eq_zero, and_iff_right rfl]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h b ↦ ?_⟩
  · ext b
    simpa [commutator_apply, eq_comm (a := D _)] using
      sub_eq_zero.mpr (congrArg snd (h (inl b))).symm
  · have h' := DFunLike.congr_fun h b.fst
    rw [commutator_apply, zero_apply, sub_eq_zero] at h'
    ext <;> simp [h']

end FirstOrder

end Derivation
