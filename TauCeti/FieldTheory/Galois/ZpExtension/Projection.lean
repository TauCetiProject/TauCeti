/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.OpenSubgroup
public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.RingTheory.Iwasawa.LayerOperators
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Discrete
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Filtration

/-!
# Finite-layer projections in a ℤₚ-extension

Restriction to `Kₙ` identifies the quotient of the infinite Galois group by `Γₙ` with
`Gal(Kₙ/K)`. Transporting the completed group algebra projection along this identification
gives the arithmetic projection. Its kernel is the principal ideal of the layer relation,
both in group coordinates and in the power-series coordinate.

This is the arithmetic layer comparison of Sharifi, *Iwasawa Theory*, Lemma 2.4.4, built
on the completed group algebra projection and kernel computations of
`TauCeti.completedGroupAlgebra`.
-/

public section

open scoped IsMulCommutative PowerSeries.WithPiTopology
open TauCeti.completedGroupAlgebra

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

/-- Restriction identifies the quotient by the layer subgroup with the layer Galois group.
It is the quotient by the open normal subgroup transported to the layer. -/
noncomputable def quotientLayerEquiv (n : ℕ) :
    Gal(L/K) ⧸ (E.layerSubgroup n).toSubgroup ≃* Gal(E.layer n/K) :=
  letI := E.isGalois
  (InfiniteGalois.quotientOpenNormalSubgroupEquiv (E.layerSubgroup n)).trans
    (IntermediateField.equivOfEq (E.layer_def n).symm).autCongr

/-- A coset acts on the layer by restriction of any representative. -/
@[simp]
theorem quotientLayerEquiv_mk (n : ℕ) (σ : Gal(L/K)) :
    E.quotientLayerEquiv n σ = σ.restrictNormal (E.layer n) := by
  let := E.isGalois
  ext x
  simp only [quotientLayerEquiv, MulEquiv.trans_apply, AlgEquiv.autCongr_apply,
    AlgEquiv.trans_apply, InfiniteGalois.quotientOpenNormalSubgroupEquiv_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
    IntermediateField.equivOfEq_apply, IntermediateField.equivOfEq_symm,
    AlgEquiv.restrictNormal_apply]

variable (R : Type*) [CommRing R]

/-- The arithmetic projection of the completed group algebra to the group ring of the
`n`-th layer, with coefficients in `R`. It is the supplied completed-group-algebra
projection followed by restriction to `Kₙ`. -/
noncomputable def layerProjection (n : ℕ) :
    completedGroupAlgebra R Gal(L/K) →ₐ[R] MonoidAlgebra R Gal(E.layer n/K) :=
  (MonoidAlgebra.domCongr R R (E.quotientLayerEquiv n)).toAlgHom.comp
    (proj R Gal(L/K) (E.layerSubgroup n))

/-- The arithmetic projection is the finite-level projection transported by Galois restriction. -/
theorem layerProjection_apply (n : ℕ) (x : completedGroupAlgebra R Gal(L/K)) :
    E.layerProjection R n x = MonoidAlgebra.domCongr R R (E.quotientLayerEquiv n)
      (proj R Gal(L/K) (E.layerSubgroup n) x) := (rfl)

/-- A group element projects to its restriction with coefficient one. -/
@[simp]
theorem layerProjection_of (n : ℕ) (σ : Gal(L/K)) :
    E.layerProjection R n (of R Gal(L/K) σ) =
      MonoidAlgebra.of R _ (σ.restrictNormal (E.layer n)) := by
  rw [layerProjection_apply, proj_of, MonoidAlgebra.domCongr_single, quotientLayerEquiv_mk,
    MonoidAlgebra.of_apply]

/-- Every group-ring element on the finite layer lifts to the completed group algebra. -/
theorem layerProjection_surjective (n : ℕ) : Function.Surjective (E.layerProjection R n) :=
  (MonoidAlgebra.domCongr R R (E.quotientLayerEquiv n)).surjective.comp
    (proj_surjective R Gal(L/K) (E.layerSubgroup n))

/-- Under the finite group algebra comparison, the map induced by restriction on
completed group algebras is precisely the arithmetic projection. -/
theorem equivMonoidAlgebra_map_restrictNormalHom (n : ℕ) (x : completedGroupAlgebra R Gal(L/K)) :
    equivMonoidAlgebra R Gal(E.layer n/K)
      (completedGroupAlgebra.map R (AlgEquiv.restrictNormalHom (E.layer n))
        (InfiniteGalois.restrictNormalHom_continuous (E.layer n)) x) = E.layerProjection R n x := by
  have h : (E.layerSubgroup n).toSubgroup ≤
      (⊥ : OpenNormalSubgroup Gal(E.layer n/K)).toSubgroup.comap
        (AlgEquiv.restrictNormalHom (E.layer n)) := by
    rw [OpenNormalSubgroup.toSubgroup_bot, ← E.fixingSubgroup_layer,
      ← IntermediateField.restrictNormalHom_ker]
    exact le_rfl
  apply (equivMonoidAlgebra R _).symm.injective
  apply (proj_bot_bijective R Gal(E.layer n/K)).injective
  let := E.isGalois
  rw [AlgEquiv.symm_apply_apply, proj_map_of_le _ _ _ (E.layerSubgroup n) ⊥ h,
    proj_equivMonoidAlgebra_symm, layerProjection_apply, ← AlgEquiv.coe_toAlgHom,
    MonoidAlgebra.domCongr_toAlgHom, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_mapDomain]
  congr 1
  funext q
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg (QuotientGroup.mk (s := (⊥ : OpenNormalSubgroup Gal(E.layer n/K)).toSubgroup))
    (E.quotientLayerEquiv_mk n σ).symm

variable {γ : Gal(L/K)} (hγ : (Subgroup.closure ({γ} : Set Gal(L/K))).topologicalClosure = ⊤)
include hγ

/-- The kernel of restriction to the `n`-th layer is generated by `γ^(p^n) - 1`. -/
theorem ker_layerProjection (n : ℕ) :
    RingHom.ker (E.layerProjection ℤ_[p] n :
      completedGroupAlgebra ℤ_[p] Gal(L/K) →+* MonoidAlgebra ℤ_[p] Gal(E.layer n/K)) =
      Ideal.span {of ℤ_[p] Gal(L/K) γ ^ p ^ n - 1} := by
  let := E.isAbelianGalois
  have h := ker_proj E.isProP hγ (E.layerSubgroup n)
  rw [← Subgroup.index_eq_card, E.index_layerSubgroup] at h
  exact (RingHom.ker_comp_of_injective _
    (MonoidAlgebra.domCongr ℤ_[p] ℤ_[p] (E.quotientLayerEquiv n)).injective).trans h

/-- In the power-series coordinate the kernel at the `n`-th layer is `(ωₙ)`. -/
theorem ker_layerProjection_comp_powerSeriesCoordinate (n : ℕ) :
    letI := E.isAbelianGalois
    letI := E.infinite_gal
    RingHom.ker (((E.layerProjection ℤ_[p] n).comp
      (powerSeriesCoordinate E.isProP hγ).toAlgHom :
      PowerSeries ℤ_[p] →+* MonoidAlgebra ℤ_[p] Gal(E.layer n/K))) =
      Ideal.span {((1 + PowerSeries.X) ^ p ^ n - 1 : PowerSeries ℤ_[p])} := by
  let := E.isAbelianGalois
  have := E.infinite_gal
  have h := ker_proj_comp_powerSeriesCoordinate E.isProP hγ (E.layerSubgroup n)
  rw [← Subgroup.index_eq_card, E.index_layerSubgroup] at h
  exact (RingHom.ker_comp_of_injective _
    (MonoidAlgebra.domCongr ℤ_[p] ℤ_[p] (E.quotientLayerEquiv n)).injective).trans h

/-- The norm polynomial in the power-series ring projects at the upper level to
the sum of the restrictions of the indicated powers. For `m ≤ n` these run through the
relative automorphisms exactly once. -/
theorem layerProjection_powerSeriesCoordinate_growthTransition (m n : ℕ) :
    letI := E.isAbelianGalois
    letI := E.infinite_gal
    E.layerProjection ℤ_[p] n (powerSeriesCoordinate E.isProP hγ
      (Iwasawa.growthTransition p ℤ_[p] (m + 1) n)) =
      ∑ i ∈ Finset.range (p ^ (n - m)),
        MonoidAlgebra.of ℤ_[p] _ ((γ ^ (i * p ^ m)).restrictNormal (E.layer n)) := by
  let := E.isAbelianGalois
  have := E.infinite_gal
  simp only [Iwasawa.growthTransition_eq_sum m n, Polynomial.coe_sum, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_sum, map_pow,
    powerSeriesCoordinate_one_add_X, layerProjection_of]
  exact Finset.sum_congr rfl fun i _ ↦
    (map_pow ((MonoidAlgebra.of ℤ_[p] _).comp (AlgEquiv.restrictNormalHom (E.layer n))) γ _).symm

end TauCeti.ZpExtension
