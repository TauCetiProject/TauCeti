/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.ScalarExtension
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.RingTheory.Derivation.Basic
import TauCeti.LinearAlgebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The Lie algebra of a group acts on charts of its homogeneous spaces

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra, and let `𝔭 ⊆ 𝔤` be a Lie subalgebra, for
instance that of a closed subgroup `P`. The group acts on `P \ G` by right translations, so `𝔤`
acts on functions on `P \ G` by vector fields. This file constructs that action on a chart,
without constructing the quotient `P \ G`.

A *chart* is a point `g ∈ G(B)`, that is, a morphism `Spec B → G`, for which the composite
`Spec B → P \ G` is infinitesimally étale. This is a condition on the logarithmic derivatives
`dlog_D g = (D g) g⁻¹` of `g` along the derivations `D` of `B`: the map

`Der_R(B) × (B ⊗ 𝔭) → B ⊗ 𝔤`, `(D, β) ↦ dlog_D g + β`,

is bijective (`LieSubalgebra.IsHomogeneousChart`). For `x ∈ 𝔤` the element `Ad g x` of `B ⊗ 𝔤` then
has a unique decomposition

`Ad g x = dlog_(D_x) g + c(x)`

with `D_x` a derivation of `B`, the **vector field** of `x`, and `c(x) ∈ B ⊗ 𝔭`, the **correction**
of `x`. Geometrically, `g · exp(ε x) = exp(ε c(x)) · (g + ε D_x g)`: translating the chart on the
right by `exp(ε x)` moves its points along `D_x`, up to the element `exp(ε c(x))` of `P` on the
left. The Maurer–Cartan equations for `dlog g` and `Ad g` give the main results of this file:

* `x ↦ D_x` is a homomorphism of Lie algebras from `𝔤` to the derivations of `B`;
* the correction is a nonabelian cocycle, `c([x, y]) = D_x c(y) - D_y c(x) + [c(x), c(y)]`.

Together they say that `x ↦ (c(x), D_x)` is a homomorphism from `𝔤` to the semidirect sum
`(B ⊗ 𝔭) ⋊ Der_R(B)` (`LieSubalgebra.IsHomogeneousChart.toSemiDirectSum`). The actions on sections
of homogeneous bundles that it induces are in
`TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Representation`.

When `P` is a Borel subgroup `B₋` and the chart is the big cell `N₊ → B₋ \ G`, the vector fields
`D_x` are polynomial, and their corrections modulo `[𝔟₋, 𝔟₋]` are the Cartan-valued corrections in
the free-field realization of affine Kac–Moody algebras.

## Main definitions

* `LieSubalgebra.homogeneousChartMap`: the map `(D, β) ↦ dlog_D g + β`.
* `LieSubalgebra.IsHomogeneousChart`: the point `g` is a chart for `𝔭`.
* `LieSubalgebra.IsHomogeneousChart.vectorField`: the homomorphism `x ↦ D_x` of Lie algebras.
* `LieSubalgebra.IsHomogeneousChart.correction`: the linear map `x ↦ c(x)`.
* `LieSubalgebra.IsHomogeneousChart.toSemiDirectSum`: the homomorphism `x ↦ (c(x), D_x)`.

## Main results

* `LieSubalgebra.IsHomogeneousChart.scalarExtensionLogDeriv_vectorField_add_correction`: the
  decomposition of `Ad g x`.
* `LieSubalgebra.IsHomogeneousChart.vectorField_eq_and_correction_eq`: its uniqueness.
* `LieSubalgebra.IsHomogeneousChart.correction_lie`: the cocycle identity.
* `LieSubalgebra.IsHomogeneousChart.mapValue`: charts can be changed by an isomorphism of coordinate
  rings, which conjugates the vector fields.
* `LieSubalgebra.IsHomogeneousChart.apply_vectorField_eq_zero_of_mem` and
  `LieSubalgebra.IsHomogeneousChart.rTensor_correction_of_mem`: at a point where the chart is the
  identity of `G`, the vector field of `x ∈ 𝔭` vanishes and its correction is `x`.
* `LieSubalgebra.IsHomogeneousChart.mem_of_vectorField_mem_ker_smul_top`: conversely, `x ∈ 𝔭` if its
  vector field vanishes at such a point.
* `LieSubalgebra.IsHomogeneousChart.mem_iff_forall_constantCoeff_vectorField_eq_zero`: on a
  polynomial chart which is the identity of `G` at the origin, `𝔭` is the stabilizer of the origin.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §5.2.
-/

public section

open scoped TensorProduct
open TauCeti Derivation

namespace LieSubalgebra

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing B] [Algebra R B]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- For a point `g ∈ G(B)` and a Lie subalgebra `𝔭` of the Lie algebra `𝔤` of `G`, the map
`(D, β) ↦ dlog_D g + β` from `Der_R(B) × (B ⊗ 𝔭)` to `B ⊗ 𝔤`. If `𝔭` is the Lie algebra of a closed
subgroup `P`, it is the differential of `P × Spec B → G`, `(p, b) ↦ p g(b)`, along `{1} × Spec B`,
translated back to the identity. -/
noncomputable def homogeneousChartMap (𝔭 : LieSubalgebra R 𝔤) (g : WithConv (H →ₐ[R] B)) :
    Derivation R B B × (B ⊗[R] 𝔭) →ₗ[B] B ⊗[R] 𝔤 :=
  (scalarExtensionLogDerivLinearMap g).coprod (𝔭.incl.baseChange B : B ⊗[R] 𝔭 →ₗ[B] B ⊗[R] 𝔤)

@[simp]
theorem homogeneousChartMap_apply (𝔭 : LieSubalgebra R 𝔤) (g : WithConv (H →ₐ[R] B))
    (D : Derivation R B B) (β : B ⊗[R] 𝔭) :
    homogeneousChartMap 𝔭 g (D, β) =
      D.scalarExtensionLogDeriv g + 𝔭.incl.baseChange B β := by
  rw [homogeneousChartMap, LinearMap.coprod_apply, scalarExtensionLogDerivLinearMap_apply,
    LieHom.coe_toLinearMap]

/-- A point `g ∈ G(B)` is a **chart of the homogeneous space** `P \ G`, for a Lie subalgebra `𝔭` of
the Lie algebra `𝔤` of `G`, if every element of `B ⊗ 𝔤` is uniquely the sum of the logarithmic
derivative `dlog_D g` of `g` along a derivation `D` of `B` and an element of `B ⊗ 𝔭`. -/
def IsHomogeneousChart (𝔭 : LieSubalgebra R 𝔤) (g : WithConv (H →ₐ[R] B)) : Prop :=
  Function.Bijective (homogeneousChartMap 𝔭 g)

theorem isHomogeneousChart_iff {𝔭 : LieSubalgebra R 𝔤} {g : WithConv (H →ₐ[R] B)} :
    IsHomogeneousChart 𝔭 g ↔ Function.Bijective (homogeneousChartMap 𝔭 g) :=
  Iff.rfl

namespace IsHomogeneousChart

variable {𝔭 : LieSubalgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  {g : WithConv (H →ₐ[R] B)} (hg : IsHomogeneousChart 𝔭 g)

local notation "ι" => LieHom.baseChange B (LieSubalgebra.incl 𝔭)

/-- The decomposition of the elements of `B ⊗ 𝔤` given by a chart, as a linear equivalence. -/
noncomputable def linearEquiv : (Derivation R B B × (B ⊗[R] 𝔭)) ≃ₗ[B] B ⊗[R] 𝔤 :=
  LinearEquiv.ofBijective _ hg

@[simp]
theorem linearEquiv_apply (z : Derivation R B B × (B ⊗[R] 𝔭)) :
    hg.linearEquiv z = homogeneousChartMap 𝔭 g z :=
  (rfl)

/-- The decomposition of `Ad g x`, as a linear map in `x ∈ 𝔤`. -/
private noncomputable def decomposition : 𝔤 →ₗ[R] Derivation R B B × (B ⊗[R] 𝔭) :=
  (hg.linearEquiv.symm.toLinearMap ∘ₗ
    (adjointLieAut R H B g).toLinearEquiv.toLinearMap).restrictScalars R ∘ₗ
      TensorProduct.mk R B 𝔤 1

private theorem homogeneousChartMap_decomposition (x : 𝔤) :
    homogeneousChartMap 𝔭 g (hg.decomposition x) = adjointLieAut R H B g (1 ⊗ₜ x) :=
  hg.linearEquiv.apply_symm_apply _

/-- **The correction** `c(x) ∈ B ⊗ 𝔭` of `x ∈ 𝔤` on a chart `g`: the component in `B ⊗ 𝔭` of the
decomposition `Ad g x = dlog_(D_x) g + c(x)`. -/
noncomputable def correction : 𝔤 →ₗ[R] B ⊗[R] 𝔭 :=
  LinearMap.snd R _ _ ∘ₗ hg.decomposition

/-- The derivation `D_x` of the decomposition `Ad g x = dlog_(D_x) g + c(x)`. -/
private noncomputable def vectorFieldAux : 𝔤 →ₗ[R] Derivation R B B :=
  LinearMap.fst R _ _ ∘ₗ hg.decomposition

private theorem vectorFieldAux_add_correction (x : 𝔤) :
    (hg.vectorFieldAux x).scalarExtensionLogDeriv g + ι (hg.correction x) =
      adjointLieAut R H B g (1 ⊗ₜ x) :=
  (homogeneousChartMap_apply ..).symm.trans (hg.homogeneousChartMap_decomposition x)

/-- The main computation: from decompositions `Ad g x = dlog_D g + β` and `Ad g y = dlog_E g + γ`,
the decomposition of `Ad g [x, y]`. -/
private theorem adjointLieAut_lie_eq {x y : 𝔤} {D E : Derivation R B B} {β γ : B ⊗[R] 𝔭}
    (hx : D.scalarExtensionLogDeriv g + ι β = adjointLieAut R H B g (1 ⊗ₜ x))
    (hy : E.scalarExtensionLogDeriv g + ι γ = adjointLieAut R H B g (1 ⊗ₜ y)) :
    ⁅D, E⁆.scalarExtensionLogDeriv g +
        ι ((D : B →ₗ[R] B).rTensor 𝔭 γ - (E : B →ₗ[R] B).rTensor 𝔭 β + ⁅β, γ⁆) =
      adjointLieAut R H B g (1 ⊗ₜ ⁅x, y⁆) := by
  -- The Maurer–Cartan equation for `Ad g`: constant elements have derivative zero.
  have hAd (F : Derivation R B B) (z : 𝔤) :
      (F : B →ₗ[R] B).rTensor 𝔤 (adjointLieAut R H B g (1 ⊗ₜ z)) =
        ⁅F.scalarExtensionLogDeriv g, adjointLieAut R H B g (1 ⊗ₜ z)⁆ := by
    rw [rTensor_derivation_adjointLieAut, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      F.map_one_eq_zero, TensorProduct.zero_tmul, map_zero, zero_add]
  have hD := hAd D y
  have hE := hAd E x
  rw [← hy, map_add, LieRing.lie_add] at hD
  rw [← hx, map_add, LieRing.lie_add] at hE
  have hxy : adjointLieAut R H B g (1 ⊗ₜ ⁅x, y⁆) =
      ⁅adjointLieAut R H B g (1 ⊗ₜ x), adjointLieAut R H B g (1 ⊗ₜ y)⁆ := by
    rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  rw [← lie_skew _ (D.scalarExtensionLogDeriv g), ← lie_skew _ (ι β)] at hE
  rw [hxy, ← hx, ← hy, scalarExtensionLogDeriv_lie]
  simp only [map_add, map_sub, LieHom.map_lie, LieHom.baseChange_rTensor, eq_sub_of_add_eq' hD,
    eq_sub_of_add_eq' hE, LieRing.add_lie, LieRing.lie_add]
  abel

include hg in
/-- **Uniqueness of the decomposition on a chart**: `dlog_D g + β` determines `D` and `β`. -/
theorem eq_and_eq_of_add_eq_add {D E : Derivation R B B} {β γ : B ⊗[R] 𝔭}
    (h : D.scalarExtensionLogDeriv g + ι β = E.scalarExtensionLogDeriv g + ι γ) :
    D = E ∧ β = γ := by
  rw [← homogeneousChartMap_apply, ← homogeneousChartMap_apply] at h
  exact Prod.ext_iff.mp (hg.injective h)

/-- **The vector fields of a chart**: the homomorphism `x ↦ D_x` from the Lie algebra `𝔤` to the
derivations of `B`, where `D_x` is determined by the decomposition `Ad g x = dlog_(D_x) g + c(x)`
with `c(x) ∈ B ⊗ 𝔭`. It is the action of `𝔤` by infinitesimal right translations of `P \ G`, read
on the chart `g`. -/
noncomputable def vectorField : 𝔤 →ₗ⁅R⁆ Derivation R B B where
  toLinearMap := hg.vectorFieldAux
  map_lie' {x y} := (hg.eq_and_eq_of_add_eq_add <|
    (hg.vectorFieldAux_add_correction ⁅x, y⁆).trans <| Eq.symm <|
      adjointLieAut_lie_eq (hg.vectorFieldAux_add_correction x)
        (hg.vectorFieldAux_add_correction y)).1

/-- **The decomposition of `Ad g x` on a chart**: `Ad g x = dlog_(D_x) g + c(x)`, for the vector
field `D_x` and the correction `c(x) ∈ B ⊗ 𝔭` of `x`. -/
theorem scalarExtensionLogDeriv_vectorField_add_correction (x : 𝔤) :
    (hg.vectorField x).scalarExtensionLogDeriv g + 𝔭.incl.baseChange B (hg.correction x) =
      adjointLieAut R H B g (1 ⊗ₜ x) :=
  hg.vectorFieldAux_add_correction x

/-- **The decomposition `Ad g x = dlog_(D_x) g + c(x)` is unique**: any decomposition of `Ad g x`
gives the vector field and the correction of `x`. -/
theorem vectorField_eq_and_correction_eq {x : 𝔤} {D : Derivation R B B} {β : B ⊗[R] 𝔭}
    (h : D.scalarExtensionLogDeriv g + 𝔭.incl.baseChange B β = adjointLieAut R H B g (1 ⊗ₜ x)) :
    hg.vectorField x = D ∧ hg.correction x = β :=
  hg.eq_and_eq_of_add_eq_add <|
    (hg.scalarExtensionLogDeriv_vectorField_add_correction x).trans h.symm

/-- The inverse of the decomposition of `B ⊗ 𝔤` on a chart sends `Ad g x` to the vector field and
the correction of `x`. -/
@[simp]
theorem linearEquiv_symm_adjointLieAut (x : 𝔤) :
    hg.linearEquiv.symm (adjointLieAut R H B g (1 ⊗ₜ x)) = (hg.vectorField x, hg.correction x) := by
  rw [LinearEquiv.symm_apply_eq, linearEquiv_apply, homogeneousChartMap_apply,
    scalarExtensionLogDeriv_vectorField_add_correction]

/-- **The correction is a nonabelian cocycle** for the vector fields:
`c([x, y]) = D_x c(y) - D_y c(x) + [c(x), c(y)]`. -/
theorem correction_lie (x y : 𝔤) :
    hg.correction ⁅x, y⁆ =
      (hg.vectorField x : B →ₗ[R] B).rTensor 𝔭 (hg.correction y) -
        (hg.vectorField y : B →ₗ[R] B).rTensor 𝔭 (hg.correction x) +
          ⁅hg.correction x, hg.correction y⁆ :=
  (hg.vectorField_eq_and_correction_eq <|
    adjointLieAut_lie_eq (hg.scalarExtensionLogDeriv_vectorField_add_correction x)
      (hg.scalarExtensionLogDeriv_vectorField_add_correction y)).2

/-- **The vector fields of a chart with their corrections**, as a homomorphism `x ↦ (c(x), D_x)`
from `𝔤` to the semidirect sum of `B ⊗ 𝔭` and the derivations of `B`. -/
noncomputable def toSemiDirectSum :
    𝔤 →ₗ⁅R⁆ (B ⊗[R] 𝔭) ⋊⁅Lie.Derivation.ofDerivation 𝔭⁆ Derivation R B B where
  toFun x := ⟨hg.correction x, hg.vectorField x⟩
  map_add' x y := LieAlgebra.SemiDirectSum.ext (map_add _ x y) (map_add _ x y)
  map_smul' r x := LieAlgebra.SemiDirectSum.ext (map_smul _ r x) (map_smul _ r x)
  map_lie' {x y} := LieAlgebra.SemiDirectSum.ext
    ((hg.correction_lie x y).trans <| by
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, Lie.Derivation.ofDerivation_apply]
      abel) (LieHom.map_lie _ x y)

@[simp]
theorem toSemiDirectSum_left (x : 𝔤) : (hg.toSemiDirectSum x).left = hg.correction x :=
  (rfl)

@[simp]
theorem toSemiDirectSum_right (x : 𝔤) : (hg.toSemiDirectSum x).right = hg.vectorField x :=
  (rfl)

/-! ### Change of coordinates -/

section MapValue

variable {C : Type*} [CommRing C] [Algebra R C] (e : B ≃ₐ[R] C)

private theorem homogeneousChartMap_mapValue (D : Derivation R B B) (β : B ⊗[R] 𝔭) :
    homogeneousChartMap 𝔭 (AlgHom.mapValue (e : B →ₐ[R] C) g)
        (D.conjAlgEquiv e, (e : B →ₐ[R] C).toLinearMap.rTensor 𝔭 β) =
      (e : B →ₐ[R] C).toLinearMap.rTensor 𝔤 (homogeneousChartMap 𝔭 g (D, β)) := by
  rw [homogeneousChartMap_apply, homogeneousChartMap_apply, map_add,
    rTensor_scalarExtensionLogDeriv D (e : B →ₐ[R] C) (D.conjAlgEquiv e) (by simp)]
  congr 1
  exact 𝔭.incl.baseChange_rTensor _ β

include hg in
/-- **Charts can be changed by an isomorphism of coordinate rings.** -/
theorem mapValue : IsHomogeneousChart 𝔭 (AlgHom.mapValue (e : B →ₐ[R] C) g) := by
  have hr (M : Type _) [AddCommGroup M] [Module R M] :
      Function.Bijective ((e : B →ₐ[R] C).toLinearMap.rTensor M) :=
    (e.toLinearEquiv.rTensor M).bijective
  have h : Function.Bijective (Prod.map (fun D : Derivation R B B ↦ D.conjAlgEquiv e)
      ((e : B →ₐ[R] C).toLinearMap.rTensor 𝔭)) :=
    .prodMap (conjAlgEquiv_bijective e) (hr 𝔭)
  refine (Function.Bijective.of_comp_iff _ h).mp ?_
  convert (hr 𝔤).comp hg using 1
  exact funext fun z ↦ homogeneousChartMap_mapValue e z.1 z.2

private theorem vectorField_mapValue_and_correction_mapValue (x : 𝔤) :
    (hg.mapValue e).vectorField x = (hg.vectorField x).conjAlgEquiv e ∧
      (hg.mapValue e).correction x =
        (e : B →ₐ[R] C).toLinearMap.rTensor 𝔭 (hg.correction x) := by
  refine (hg.mapValue e).vectorField_eq_and_correction_eq ?_
  have h := homogeneousChartMap_mapValue (g := g) e (hg.vectorField x) (hg.correction x)
  rw [homogeneousChartMap_apply, homogeneousChartMap_apply,
    hg.scalarExtensionLogDeriv_vectorField_add_correction, rTensor_adjointLieAut] at h
  simpa using h

/-- The vector fields of a chart in other coordinates. -/
@[simp]
theorem vectorField_mapValue (x : 𝔤) :
    (hg.mapValue e).vectorField x = (hg.vectorField x).conjAlgEquiv e :=
  (hg.vectorField_mapValue_and_correction_mapValue e x).1

/-- The correction of a chart in other coordinates. -/
@[simp]
theorem correction_mapValue (x : 𝔤) :
    (hg.mapValue e).correction x = (e : B →ₐ[R] C).toLinearMap.rTensor 𝔭 (hg.correction x) :=
  (hg.vectorField_mapValue_and_correction_mapValue e x).2

end MapValue

/-! ### The base point -/

section BasePoint

variable {ε : B →ₐ[R] R}

private theorem linearEquiv_symm_one_tmul {x : 𝔤} (hx : x ∈ 𝔭) :
    hg.linearEquiv.symm (1 ⊗ₜ x) = (0, 1 ⊗ₜ ⟨x, hx⟩) := by
  rw [LinearEquiv.symm_apply_eq, linearEquiv_apply, homogeneousChartMap_apply]
  simp

/-- At a base point where the chart is the identity of `G`, the vector field and the correction of
`x ∈ 𝔭` have the same values as `0` and the constant `x`. The values are taken by a map `χ` which is
semilinear over the evaluation `ε` at the base point. -/
private theorem apply_vectorField_correction_of_mem (hε : AlgHom.mapValue ε g = 1) {x : 𝔤}
    (hx : x ∈ 𝔭) {N : Type*} [AddCommGroup N] [Module R N]
    (χ : Derivation R B B × (B ⊗[R] 𝔭) →ₛₗ[(ε : B →+* R)] N) :
    χ (hg.vectorField x, hg.correction x) = χ (0, 1 ⊗ₜ ⟨x, hx⟩) := by
  have h := (χ.comp hg.linearEquiv.symm.toLinearMap).apply_eq_apply_one_tmul_lid_rTensor
    (adjointLieAut R H B g (1 ⊗ₜ x))
  simpa [rTensor_adjointLieAut, hε, hg.linearEquiv_symm_one_tmul hx] using h

/-- **The elements of `𝔭` fix the base point**: if the chart is the identity of `G` at the point
`ε`, then the vector fields of the elements of `𝔭` vanish at `ε`. -/
theorem apply_vectorField_eq_zero_of_mem (hε : AlgHom.mapValue ε g = 1) {x : 𝔤} (hx : x ∈ 𝔭)
    (b : B) : ε (hg.vectorField x b) = 0 := by
  let v : Derivation R B B × (B ⊗[R] 𝔭) →ₗ[B] B :=
    { toFun z := z.1 b, map_add' y z := by simp, map_smul' c z := by simp }
  simpa [v] using
    hg.apply_vectorField_correction_of_mem hε hx ((ε : B →+* R).toSemilinearMap.comp v)

/-- **The correction of an element of `𝔭` at the base point** is the element itself: if the chart is
the identity of `G` at the point `ε`, then `c(x)` has the value `x` at `ε` for `x ∈ 𝔭`. -/
theorem rTensor_correction_of_mem (hε : AlgHom.mapValue ε g = 1) {x : 𝔤} (hx : x ∈ 𝔭) :
    ε.toLinearMap.rTensor 𝔭 (hg.correction x) = 1 ⊗ₜ ⟨x, hx⟩ := by
  let χ : Derivation R B B × (B ⊗[R] 𝔭) →ₛₗ[(ε : B →+* R)] R ⊗[R] 𝔭 :=
    { toFun z := ε.toLinearMap.rTensor 𝔭 z.2
      map_add' y z := by simp
      map_smul' c z := by
        rw [Prod.smul_snd, AlgHom.rTensor_toLinearMap_apply_smul, AlgHom.coe_toRingHom] }
  simpa [χ] using hg.apply_vectorField_correction_of_mem hε hx χ

include hg in
/-- **The stabilizer of the base point is `𝔭`**: if the chart is the identity of `G` at the point
`ε` and the vector field of `x` vanishes at `ε`, as a combination of derivations with coefficients
in the kernel of `ε`, then `x ∈ 𝔭`. The converse direction is
`LieSubalgebra.IsHomogeneousChart.apply_vectorField_eq_zero_of_mem`. -/
theorem mem_of_vectorField_mem_ker_smul_top (hε : AlgHom.mapValue ε g = 1) {x : 𝔤}
    (hx : hg.vectorField x ∈ RingHom.ker (ε : B →+* R) • (⊤ : Submodule B (Derivation R B B))) :
    x ∈ 𝔭 := by
  let χ : B ⊗[R] 𝔤 →ₗ[R] 𝔤 := (TensorProduct.lid R 𝔤).toLinearMap ∘ₗ ε.toLinearMap.rTensor 𝔤
  have hχ (b : B) (z : B ⊗[R] 𝔤) : χ (b • z) = ε b • χ z := by
    rw [LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply_smul, _root_.map_smul,
      LinearMap.comp_apply]
  have h1 : χ (scalarExtensionLogDerivLinearMap g (hg.vectorField x)) = 0 := by
    refine Submodule.smul_induction_on hx (fun b hb D _ ↦ ?_) fun D E hD hE ↦ ?_
    · have hb' : ε b = 0 := RingHom.mem_ker.mp hb
      rw [_root_.map_smul, hχ, hb', zero_smul]
    · rw [map_add, map_add, hD, hE, add_zero]
  have h2 (β : B ⊗[R] 𝔭) : χ (𝔭.incl.baseChange B β) ∈ 𝔭 := by
    induction β with
    | add β γ hβ hγ => rw [map_add, map_add]; exact 𝔭.add_mem hβ hγ
    | tmul b y => simpa [χ] using 𝔭.smul_mem (ε b) y.property
  have h := congrArg χ (hg.scalarExtensionLogDeriv_vectorField_add_correction x)
  rw [map_add, ← scalarExtensionLogDerivLinearMap_apply, h1, zero_add] at h
  have h3 : χ (adjointLieAut R H B g (1 ⊗ₜ x)) = x := by
    simp [χ, rTensor_adjointLieAut, hε]
  rw [← h3, ← h]
  exact h2 _

/-- If a polynomial chart of `P \ G` is the identity of `G` at the origin, then `𝔭` is the
stabilizer of the origin: it consists of the elements whose vector fields vanish there. -/
theorem mem_iff_forall_constantCoeff_vectorField_eq_zero {σ : Type*} [Finite σ]
    {g : WithConv (H →ₐ[R] MvPolynomial σ R)} (hg : IsHomogeneousChart 𝔭 g)
    (hg0 : AlgHom.mapValue (MvPolynomial.aeval (0 : σ → R)) g = 1) (x : 𝔤) :
    x ∈ 𝔭 ↔ ∀ i, MvPolynomial.constantCoeff (hg.vectorField x (MvPolynomial.X i)) = 0 := by
  refine ⟨fun hx i ↦ by
    simpa using hg.apply_vectorField_eq_zero_of_mem hg0 hx (MvPolynomial.X i), fun hx ↦ ?_⟩
  have := Fintype.ofFinite σ
  classical
  refine hg.mem_of_vectorField_mem_ker_smul_top hg0 ?_
  have h : hg.vectorField x =
      ∑ i, hg.vectorField x (MvPolynomial.X i) • MvPolynomial.pderiv i :=
    MvPolynomial.derivation_ext fun j ↦ by
      simp [← Derivation.coeFn_coe, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul
    (RingHom.mem_ker.mpr (by simpa using hx i)) Submodule.mem_top

end BasePoint

end IsHomogeneousChart

end LieSubalgebra
