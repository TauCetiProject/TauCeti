/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint

/-!
# Central closed subgroups under base change

This file proves that extension of scalars preserves central Hopf ideals (equivalently, central
closed subgroup schemes), and that transport of Hopf ideals along a `k`-algebra equivalence
preserves and reflects centrality.

## Main declarations

* `TauCeti.CommHopfAlgCat.isCentral_baseChangeHopfIdeal`: base change preserves central Hopf
  ideals.
* `TauCeti.CommHopfAlgCat.isCentral_mapBaseChangeHopfIdeal_iff`: transport of Hopf ideals along a
  `k`-algebra equivalence preserves and reflects centrality.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.k, 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

namespace TauCeti.CommHopfAlgCat

universe u v w x

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}

/-- Base change preserves central Hopf ideals, or equivalently central closed subgroup schemes. -/
theorem isCentral_baseChangeHopfIdeal
    {K : Type w} [CommRing K] [Algebra k K] {J : HopfIdeal k H} (hJ : J.IsCentral) :
    (baseChangeHopfIdeal (K := K) J).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A g hg
  have hrestrictMem :=
    (mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff (K := K) A J g).mp hg
  have hrestrictCentral :=
    isCentralPoint_of_mem_quotientPointsSubgroup H J hJ _ hrestrictMem
  exact (isCentralPoint_baseChangePointsMulEquiv_iff H A g).mp hrestrictCentral

private theorem isCentral_mapBaseChangeHopfIdeal
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) {I : HopfIdeal K₁ (baseChange (K := K₁) H)} (hI : I.IsCentral) :
    (mapBaseChangeHopfIdeal e I).IsCentral := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  let _ : IsScalarTower k K₁ K₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e (fun _ ↦ rfl)]
  exact (isCentral_baseChangeHopfIdeal hI).comapOfSurjective_of_bijective _
    (EquivLike.injective
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm)
    (EquivLike.surjective
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm)

/-- Transport of Hopf ideals along a `k`-algebra equivalence preserves and reflects centrality. -/
@[simp]
theorem isCentral_mapBaseChangeHopfIdeal_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    (mapBaseChangeHopfIdeal e I).IsCentral ↔ I.IsCentral :=
  ⟨fun h ↦ by simpa only [mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal] using
    isCentral_mapBaseChangeHopfIdeal e.symm h, isCentral_mapBaseChangeHopfIdeal e⟩

end TauCeti.CommHopfAlgCat
