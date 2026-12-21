/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Central closed subgroups under base change

This file proves that extension of scalars preserves central Hopf ideals (equivalently, central
closed subgroup schemes), that a faithfully flat extension of scalars also reflects them, and that
transport of Hopf ideals along a `k`-algebra equivalence preserves and reflects centrality.

## Main declarations

* `TauCeti.CommHopfAlgCat.isCentral_baseChangeHopfIdeal`: base change preserves central Hopf
  ideals.
* `TauCeti.CommHopfAlgCat.isCentral_baseChangeHopfIdeal_iff`: a faithfully flat base change
  preserves and reflects centrality of closed subgroup schemes.
* `TauCeti.CommHopfAlgCat.isCentral_mapBaseChangeHopfIdeal_iff`: transport of Hopf ideals along a
  `k`-algebra equivalence preserves and reflects centrality.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.k, 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

open scoped TensorProduct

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

section FaithfullyFlat

variable {K : Type w} [CommRing K] [Algebra k K] [Module.FaithfullyFlat k K]

/-- Centrality of a closed subgroup scheme is reflected by a faithfully flat base change. Every
point of the subgroup and every test point extend to the value algebra `K ⊗[k] B`, where they
commute, and `B` embeds in `K ⊗[k] B`. -/
theorem isCentral_of_baseChangeHopfIdeal {J : HopfIdeal k H}
    (hJ : (baseChangeHopfIdeal (K := K) J).IsCentral) : J.IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  let j : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Module.FaithfullyFlat.tensorProduct_mk_injective B
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K ⊗[k] B)
  have hmem : e (AlgHom.mapValue (j.comp φ) g) ∈
      quotientPointsSubgroup (baseChange (K := K) H) (baseChangeHopfIdeal (K := K) J)
        (CommAlgCat.of K (K ⊗[k] B)) :=
    (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem J _).mp
      (mapValue_mem_quotientPointsSubgroup H J (j.comp φ) hg)
  have hcentral : HopfAlgebra.IsCentralPoint (AlgHom.mapValue (j.comp φ) g) := by
    rw [← e.symm_apply_apply (AlgHom.mapValue (j.comp φ) g),
      HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff]
    exact isCentralPoint_of_mem_quotientPointsSubgroup _ _ hJ _ hmem
  refine Commute.of_map (AlgHom.mapValue_injective (H := H) hj) ?_
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  exact hcentral.commute _

/-- A faithfully flat base change preserves and reflects centrality of closed subgroup
schemes. -/
-- Do not index on the bundled carrier, whose coercion may reduce before simplification.
@[simp]
theorem isCentral_baseChangeHopfIdeal_iff (J : HopfIdeal k H) :
    (baseChangeHopfIdeal (K := K) J).IsCentral
      (H := no_index (baseChange (K := K) H : Type (max v w))) ↔ J.IsCentral :=
  ⟨isCentral_of_baseChangeHopfIdeal, isCentral_baseChangeHopfIdeal⟩

end FaithfullyFlat

/-- Transport of Hopf ideals along a `k`-algebra equivalence preserves and reflects centrality. -/
@[simp]
theorem isCentral_mapBaseChangeHopfIdeal_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    (mapBaseChangeHopfIdeal e I).IsCentral ↔ I.IsCentral :=
  ⟨fun h ↦ by simpa only [mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal] using
    isCentral_mapBaseChangeHopfIdeal e.symm h, isCentral_mapBaseChangeHopfIdeal e⟩

end TauCeti.CommHopfAlgCat
