/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Base change of the normalizer of a closed subgroup

Let `G = Spec H` be an affine group over a field `k`, let `K` be a closed subgroup cut out by a
Hopf ideal `J`, and let `k → L` be a field extension. This file proves that forming the
normalizer commutes with base change:

```text
  baseChangeHopfIdeal (J.normalizer) = (baseChangeHopfIdeal J).normalizer,
```

that is, `N_G(K)_L = N_{G_L}(K_L)` as closed subgroups of `G_L`.

On points over an `L`-algebra `A`, a point of `G_L` is the same as a point of `G` with values in
`A` viewed as a `k`-algebra, and the two normalizers are described by universally normalizing
`K` after every extension of the value algebra. An extension of `A` as a `k`-algebra is again an
`L`-algebra through `A`, so the two universal conditions test the same extensions.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_symm_mem_quotientPointsSubgroup_normalizer_iff`:
  a point of `G_L` normalizes `K_L` universally exactly when the corresponding point of `G`
  normalizes `K` universally.
* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_normalizer`: the base change of the normalizer is
  the normalizer of the base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j, pp. 31–33.
* The comparison of the two universal conditions follows the proof of
  `TauCeti.HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff` in
  `TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint`.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w x

section CommRing

variable {k : Type u} {L : Type w} [CommRing k] [CommRing L] [Algebra k L]
  {H : _root_.CommHopfAlgCat.{v} k}

/-- The normalizing condition for one test point, transported along base change. For an
`L`-algebra map `φ : A → C` and a `C`-point `h` of `G_L`, conjugation by the image of `g ∈ G_L(A)`
preserves membership of `h` in `K_L(C)` exactly when conjugation by the image of the corresponding
point of `G` preserves membership of the corresponding point of `G` in `K(C)`. -/
private theorem conj_mem_baseChangeHopfIdeal_iff (J : HopfIdeal k H)
    {A C : Type (max v w x)} [CommRing A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
    [CommRing C] [Algebra L C] [Algebra k C] [IsScalarTower k L C] (φ : A →ₐ[L] C)
    (g : WithConv (L ⊗[k] H →ₐ[L] A)) (h : WithConv (L ⊗[k] H →ₐ[L] C)) :
    (h ∈ quotientPointsSubgroup (baseChange (K := L) H) (baseChangeHopfIdeal (K := L) J)
          (CommAlgCat.of L C) ↔
        AlgHom.mapValue φ g * h * (AlgHom.mapValue φ g)⁻¹ ∈
          quotientPointsSubgroup (baseChange (K := L) H) (baseChangeHopfIdeal (K := L) J)
            (CommAlgCat.of L C)) ↔
      ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := C)).symm h ∈
          quotientPointsSubgroup H J (CommAlgCat.of k C) ↔
        AlgHom.mapValue (φ.restrictScalars k)
              ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := A)).symm g) *
            (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := C)).symm h *
            (AlgHom.mapValue (φ.restrictScalars k)
              ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := A)).symm g))⁻¹ ∈
          quotientPointsSubgroup H J (CommAlgCat.of k C)) := by
  rw [mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := L) J
      ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := C)).symm h),
    mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := L) J, map_mul, map_mul,
    map_inv, MulEquiv.apply_symm_apply, ← AlgHom.mapValue_baseChangePointsMulEquiv,
    MulEquiv.apply_symm_apply]

end CommRing

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
  {H : _root_.CommHopfAlgCat.{v} k}

/-- **Points of the normalizer under base change.** A point `g` of `G_L` with values in an
`L`-algebra `A` lies in the normalizer of `K_L` exactly when the corresponding point of `G`, with
values in `A` viewed as a `k`-algebra, lies in the normalizer of `K`. -/
theorem baseChangePointsMulEquiv_symm_mem_quotientPointsSubgroup_normalizer_iff
    (J : HopfIdeal k H) {A : Type (max v w x)} [CommRing A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] (g : WithConv (L ⊗[k] H →ₐ[L] A)) :
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := A)).symm g ∈
        quotientPointsSubgroup H J.normalizer (CommAlgCat.of k A) ↔
      g ∈ quotientPointsSubgroup (baseChange (K := L) H)
        (baseChangeHopfIdeal (K := L) J).normalizer (CommAlgCat.of L A) := by
  rw [HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff.{u, v, max w x},
    HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff.{w, max w v, x}]
  -- Below, `HopfAlgebra.mapPoints φ` is `AlgHom.mapValue φ.hom` (`HopfAlgebra.mapPoints_apply`)
  -- and a bundled algebra `C` is `CommAlgCat.of _ C` by structure eta; `exact` uses both to match
  -- the two universal conditions with the unbundled `conj_mem_baseChangeHopfIdeal_iff`.
  constructor
  · -- A test extension of `A` over `L` is a test extension over `k` by restricting scalars.
    intro hg C φ h
    let _ : Algebra k C := Algebra.compHom C (algebraMap k L)
    have : IsScalarTower k L C := IsScalarTower.of_algebraMap_eq' rfl
    exact (conj_mem_baseChangeHopfIdeal_iff J φ.hom g h).mpr
      (hg (CommAlgCat.of k C) (CommAlgCat.ofHom (φ.hom.restrictScalars k)) _)
  · -- A test extension `φ : A → C` over `k` becomes one over `L` through `A`.
    intro hg C φ h
    let _ : Algebra L C := (φ.hom.domRestrict L).toRingHom.toAlgebra
    have : IsScalarTower k L C := IsScalarTower.of_algHom (φ.hom.domRestrict L)
    let φL : A →ₐ[L] C := φ.hom.extendScalars L
    have hφ : φL.restrictScalars k = φ.hom := AlgHom.ext fun _ ↦ rfl
    have key := conj_mem_baseChangeHopfIdeal_iff J φL g
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := C) h)
    rw [MulEquiv.symm_apply_apply, hφ] at key
    exact key.mp (hg (CommAlgCat.of L C) (CommAlgCat.ofHom φL) _)

/-- **Formation of the normalizer commutes with field extension.** For a field extension `k → L`,
the base change of the normalizer `N_G(K)` of the closed subgroup `K` cut out by `J` is the
normalizer of the base-changed subgroup `K_L` in `G_L`. -/
@[simp]
theorem baseChangeHopfIdeal_normalizer (J : HopfIdeal k H) :
    baseChangeHopfIdeal (K := L) J.normalizer = (baseChangeHopfIdeal (K := L) J).normalizer := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  let _ : Algebra k A := Algebra.compHom A (algebraMap k L)
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq' rfl
  ext g
  rw [← baseChangePointsMulEquiv_symm_mem_quotientPointsSubgroup_normalizer_iff,
    mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := L) J.normalizer
      ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := A)).symm g),
    MulEquiv.apply_symm_apply]
  -- The value algebra `CommAlgCat.of L A` is `A` itself, by structure eta.
  exact Iff.rfl

end TauCeti.CommHopfAlgCat
