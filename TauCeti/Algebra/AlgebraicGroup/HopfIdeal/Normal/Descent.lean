/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Descent of normal closed subgroups

Normality of a closed subgroup can be checked after a pure extension of scalars, for instance a
faithfully flat one such as an extension of the ground field. The pointwise criterion for normality
is reflected by the injective map from any value algebra into its scalar extension. This permits
descent of the normality condition in the construction of solvable radicals.

## Main results

* `TauCeti.CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal_of_isPure`: a pure base change reflects
  normality of closed subgroup schemes.
* `TauCeti.CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal` and
  `TauCeti.CommHopfAlgCat.isNormal_baseChangeHopfIdeal_iff`: a faithfully flat base change reflects
  normality of closed subgroup schemes.
* `TauCeti.CommHopfAlgCat.isNormal_mapScalarsHopfIdeal_iff` and
  `TauCeti.CommHopfAlgCat.isNormal_mapScalarsHopfIdeal_algEquiv_iff`: normality is preserved and
  reflected by base change along a pure homomorphism of `k`-algebras, in particular along an
  equivalence.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x

variable {k : Type u} [CommRing k]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- Normality of a closed subgroup is reflected by base change along a pure map `k → K`. -/
theorem isNormal_of_baseChangeHopfIdeal_of_isPure {K : Type w} [CommRing K] [Algebra k K]
    (hK : (algebraMap k K).IsPure) {I : HopfIdeal k H}
    (hI : (baseChangeHopfIdeal (K := K) I).IsNormal) : I.IsNormal := by
  rw [isNormal_iff_quotientPointsSubgroup_normal]
  intro A
  refine ⟨fun n hn g ↦ ?_⟩
  let B := K ⊗[k] A
  let j : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let _ : Algebra K B := Algebra.TensorProduct.leftAlgebra
  let _ : IsScalarTower k K B := inferInstance
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := B)
  have hn' : e (AlgHom.mapValue j n) ∈
      quotientPointsSubgroup (baseChange (K := K) H)
        (baseChangeHopfIdeal (K := K) I) (CommAlgCat.of K B) :=
    (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem I _).mp
      (mapValue_mem_quotientPointsSubgroup H I j hn)
  have hconj : e (AlgHom.mapValue j (g * n * g⁻¹)) ∈
      quotientPointsSubgroup (baseChange (K := K) H)
        (baseChangeHopfIdeal (K := K) I) (CommAlgCat.of K B) := by
    simpa only [map_mul, map_inv] using
      (quotientPointsSubgroup_normal _ _ hI (CommAlgCat.of K B)).conj_mem
        _ hn' (e (AlgHom.mapValue j g))
  have hmap :=
    (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem I _).mpr hconj
  rw [mem_quotientPointsSubgroup_iff] at hmap ⊢
  intro x hx
  have hinj : Function.Injective j := fun a b h ↦ hK.injective_tensorProduct_mk A <| by
    simpa only [j, B, Algebra.TensorProduct.includeRight_apply, TensorProduct.mk_apply] using h
  have hz : j ((g * n * g⁻¹).ofConv x) = 0 := by
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using hmap x hx
  exact hinj (hz.trans (map_zero j).symm)

section FaithfullyFlat

variable {K : Type w} [CommRing K] [Algebra k K] [Module.FaithfullyFlat k K]

/-- Normality of a closed subgroup is reflected by a faithfully flat base change. -/
theorem isNormal_of_baseChangeHopfIdeal {I : HopfIdeal k H}
    (hI : (baseChangeHopfIdeal (K := K) I).IsNormal) : I.IsNormal :=
  isNormal_of_baseChangeHopfIdeal_of_isPure
    (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›).isPure hI

/-- A closed subgroup is normal exactly when its base change along a faithfully flat extension of
scalars is normal. -/
@[simp]
theorem isNormal_baseChangeHopfIdeal_iff (I : HopfIdeal k H) :
    (baseChangeHopfIdeal (K := K) I).IsNormal ↔ I.IsNormal :=
  ⟨isNormal_of_baseChangeHopfIdeal, isNormal_baseChangeHopfIdeal⟩

end FaithfullyFlat

/-- A closed subgroup is normal exactly when its base change along a pure homomorphism of
`k`-algebras, for instance a faithfully flat one, is normal. -/
theorem isNormal_mapScalarsHopfIdeal_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    {f : K₁ →ₐ[k] K₂} (hf : f.toRingHom.IsPure)
    {I : HopfIdeal K₁ (baseChange (K := K₁) H)} :
    (mapScalarsHopfIdeal f I).IsNormal ↔ I.IsNormal := by
  refine ⟨fun h ↦ ?_, isNormal_mapScalarsHopfIdeal f⟩
  let _ : Algebra K₁ K₂ := f.toRingHom.toAlgebra
  have : IsScalarTower k K₁ K₂ := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  rw [← RingHom.algebraMap_toAlgebra f.toRingHom] at hf
  refine isNormal_of_baseChangeHopfIdeal_of_isPure hf ?_
  rw [← comapOfSurjective_mapScalarsHopfIdeal f f.algebraMap_toAlgebra_apply]
  exact h.comapOfSurjective_of_bijective _
    (EquivLike.injective (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂)) _

/-- Transport of Hopf ideals along a `k`-algebra equivalence preserves and reflects normality. -/
@[simp]
theorem isNormal_mapScalarsHopfIdeal_algEquiv_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    (mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) I).IsNormal ↔ I.IsNormal :=
  isNormal_mapScalarsHopfIdeal_iff (.of_bijective e.bijective)

end TauCeti.CommHopfAlgCat
