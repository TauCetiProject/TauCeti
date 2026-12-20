/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RegularChart
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.MvPolynomial.Laurent.KaehlerDifferential
import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.RingTheory.DeRham.FormallyEtale

/-!
# Toric logarithmic differential forms and global sections

For a commutative ring `R` and a lattice `N` with character group `M = N →+ ℤ`, every character
`m : M` gives a monomial unit `z^m` in the torus coordinate ring `R[M]` and a closed logarithmic
one-form `d(z^m)/z^m`. Extending by exterior multiplication defines
`torusDlog R N p : ⋀[ℤ]^p M →ₗ[ℤ] DeRham.Forms R R[M] p`.

For a toric cone `σ`, `toricLogForms R hi hσ p` consists of torus forms `η` such that `f • η` and
`f • dη` extend to regular forms on `R[P_σ]` for every `f` in `⨅ ρ, rayChartIdeal hi hσ R ρ`. On a
regular cone `σ`, this coincides with `DeRham.logForms` along the product of the regular boundary
coordinates and is canonically isomorphic to `R[P_σ] ⊗[ℤ] ⋀[ℤ]^p M`. Specializing to the zero cone
identifies `R[M] ⊗[ℤ] ⋀[ℤ]^p M ≃ₗ[R[M]] Ω^p(R[M]/R)` for any finite free lattice `N`.

For a nonempty fan `Φ`, intersecting over all cones defines
global logarithmic forms `fanLogForms R Φ p`.
When `Φ` is regular and complete, they are canonically `R ⊗[ℤ] ⋀[ℤ]^p M` and all closed; in top
degree a basis of `N` produces the volume form `toricVolumeForm`. The examples for `ℙ¹` and the
rank-zero fan are in `Examples.ProjectiveLine.LogForms` and `Examples.Point`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2,
  Example 2-5 and §3.1.
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.2)–(3.1.3).
* W. Fulton, *Introduction to Toric Varieties*, §§3.1, 4.3.
-/

public section

open Module.Basis
open AddMonoidAlgebra TensorProduct
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

section TorusDlog

variable (R : Type*) [CommRing R] {N : Type*} [AddCommGroup N]

variable (N)

/-- The logarithmic differential map `M →ₗ[ℤ] Ω¹(R[M]/R)`, sending `m` to `d(z^m)/z^m`. -/
noncomputable def torusDlogOne :
    (N →+ ℤ) →ₗ[ℤ] DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1 := AddMonoidHom.toIntLinearMap
    { toFun := fun m ↦ DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (groupAlgebraUnit R m)
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp [groupAlgebraUnit_add] }

variable {R N}
@[simp] theorem torusDlogOne_apply (m : N →+ ℤ) :
    torusDlogOne R N m =
      DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (groupAlgebraUnit R m) := (rfl)
variable (R N)

/-- The exterior-power logarithmic differential map `⋀[ℤ]^p M →ₗ[ℤ] Ω^p(R[M]/R)`,
sending `m₁ ∧ ⋯ ∧ m_p` to `dlog(z^{m₁}) ∧ ⋯ ∧ dlog(z^{m_p})`. -/
noncomputable def torusDlog (p : ℕ) :
    ⋀[ℤ]^p (N →+ ℤ) →ₗ[ℤ] DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  (((exteriorPower.restrictScalars ℤ (AddMonoidAlgebra R (N →+ ℤ))
      (KaehlerDifferential R (AddMonoidAlgebra R (N →+ ℤ))) p).comp
    (exteriorPower.map p (((exteriorPower.oneEquiv _ _).toLinearMap.restrictScalars ℤ).comp
      (torusDlogOne R N)))).toAddMonoidHom).toIntLinearMap

variable {R N}
theorem torusDlog_ιMulti (p : ℕ) (m : Fin p → (N →+ ℤ)) :
    torusDlog R N p (exteriorPower.ιMulti ℤ p m) =
      exteriorPower.ιMulti (AddMonoidAlgebra R (N →+ ℤ)) p
        (fun k ↦ exteriorPower.oneEquiv _ _ (torusDlogOne R N (m k))) := by
    -- Unfold the composite through toIntLinearMap to expose the exterior power map.
    change exteriorPower.restrictScalars ℤ _ _ p (exteriorPower.map p _ _) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.restrictScalars_ιMulti]
    apply congrArg (exteriorPower.ιMulti (AddMonoidAlgebra R (N →+ ℤ)) p)
    funext k
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap]

@[simp] theorem coe_torusDlog_ιMulti (p : ℕ) (m : Fin p → (N →+ ℤ)) :
    ((torusDlog R N p (exteriorPower.ιMulti ℤ p m) :
        DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
      ExteriorAlgebra (AddMonoidAlgebra R (N →+ ℤ))
        (KaehlerDifferential R (AddMonoidAlgebra R (N →+ ℤ)))) =
      (List.ofFn fun k ↦ ((torusDlogOne R N (m k) :
        DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) :
          ExteriorAlgebra (AddMonoidAlgebra R (N →+ ℤ))
            (KaehlerDifferential R (AddMonoidAlgebra R (N →+ ℤ))))).prod := by
  rw [torusDlog_ιMulti, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  congr 1; exact List.ext_getElem (by simp) fun k _ _ ↦ by simp

@[simp] theorem torusDlog_one (m : N →+ ℤ) :
    torusDlog R N 1 (exteriorPower.ιMulti ℤ 1 ![m]) = torusDlogOne R N m :=
  Subtype.ext (by simp [List.ofFn_succ])

/-- Multiplication by the characteristic kills every form in the image of `torusDlog`. -/
theorem torusDlog_nsmul_eq_zero_of_charP (p : ℕ) [CharP R p] (q : ℕ)
    (ω : ⋀[ℤ]^q (N →+ ℤ)) : torusDlog R N q (p • ω) = 0 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]

/-- In characteristic `p`, `d(z^{pm})/z^{pm} = 0`. -/
theorem torusDlogOne_nsmul_eq_zero_of_charP (p : ℕ) [CharP R p] (m : N →+ ℤ) :
    torusDlogOne R N (p • m) = 0 := by
  simpa only [map_nsmul, torusDlog_one] using
    (torusDlog_nsmul_eq_zero_of_charP (R := R) p 1 (exteriorPower.ιMulti ℤ 1 ![m]))

/-- Every form in the image of `torusDlog` is closed under the de Rham differential. -/
@[simp] theorem d_torusDlog (p : ℕ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    DeRham.d R (AddMonoidAlgebra R (N →+ ℤ)) p (torusDlog R N p ω) = 0 := by
  refine Submodule.span_induction (fun _ ⟨m, hm⟩ ↦ hm ▸ Subtype.ext ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h ↦ by simp [h])
    (exteriorPower.mem_span_ιMulti ω)
  rw [DeRham.coe_d, ZeroMemClass.coe_zero, coe_torusDlog_ιMulti]
  refine (TauCeti.KaehlerDeRham.isDGAlgebra R _).mem_cycles.mp (Subalgebra.list_prod_mem _ ?_)
  intro v hv; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv; rw [IsDGAlgebra.mem_cycles]
  simpa only [torusDlogOne_apply, DeRham.coe_d, ZeroMemClass.coe_zero] using
    congrArg Subtype.val (DeRham.d_dlogForm (A := R) (groupAlgebraUnit R (m k)))

variable (R N)

/-- The `R[M]`-linear map `R[M] ⊗[ℤ] ⋀[ℤ]^p M →ₗ[R[M]] Ω^p(R[M]/R)`. -/
noncomputable def torusLogMap (p : ℕ) :
    (AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[AddMonoidAlgebra R (N →+ ℤ)]
      DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  (torusDlog R N p).liftBaseChange (AddMonoidAlgebra R (N →+ ℤ))

/-- The constant-coefficient map `R ⊗[ℤ] ⋀[ℤ]^p M →ₗ[R] Ω^p(R[M]/R)`. -/
noncomputable def toricGlobalLogMap (p : ℕ) :
    (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[R] DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  (torusDlog R N p).liftBaseChange R

variable {R N}
@[simp] theorem torusLogMap_tmul (p : ℕ) (a : AddMonoidAlgebra R (N →+ ℤ)) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusLogMap R N p (a ⊗ₜ ω) = a • torusDlog R N p ω := by
  rw [torusLogMap, LinearMap.liftBaseChange_tmul]
@[simp] theorem toricGlobalLogMap_tmul (p : ℕ) (r : R) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    toricGlobalLogMap R N p (r ⊗ₜ ω) = r • torusDlog R N p ω := by
  rw [toricGlobalLogMap, LinearMap.liftBaseChange_tmul]

end TorusDlog

section ChartDefinition

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i)


/-- Chart-linear logarithmic forms, cut out by all elements of the boundary ideal. -/
noncomputable def chartLogForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (p : ℕ) :
    letI := chartToTorusAlgebra R hi σ
    Submodule (affineChartRing R hi σ) (DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :=
  letI := chartToTorusAlgebra R hi σ
  haveI : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
    chartToTorusIsScalarTower R hi σ
  ⨅ f ∈ ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ,
    DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) f p

/-- The chart logarithmic forms viewed as a submodule over the base ring. -/
noncomputable def toricLogForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (p : ℕ) :
    Submodule R (DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :=
  letI := chartToTorusAlgebra R hi σ
  haveI : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
    chartToTorusIsScalarTower R hi σ
  (chartLogForms R hi hσ p).restrictScalars R

@[simp] theorem mem_toricLogForms_iff_mem_chartLogForms {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    η ∈ toricLogForms R hi hσ p ↔ η ∈ chartLogForms R hi hσ p := Iff.rfl

variable {R hi}

theorem mem_toricLogForms_iff {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    η ∈ toricLogForms R hi hσ p ↔
      ∀ f ∈ ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ,
        chartToTorus R hi σ f • η ∈ Set.range (DeRham.pullback (chartToTorus R hi σ) p) ∧
        chartToTorus R hi σ f • DeRham.d R _ p η ∈
          Set.range (DeRham.pullback (chartToTorus R hi σ) (p + 1)) := by
  let _ := chartToTorusAlgebra R hi σ
  have _ : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
    chartToTorusIsScalarTower R hi σ
  have hsmul (q : ℕ) (a : affineChartRing R hi σ)
      (ζ : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) q) : a • ζ = chartToTorus R hi σ a • ζ := by
    rw [← IsScalarTower.algebraMap_smul (AddMonoidAlgebra R (N →+ ℤ)) a ζ,
      algebraMap_eq_chartToTorus]
    exact congrArg (· • ζ) (congrFun (AlgHom.coe_toRingHom (chartToTorus R hi σ)) a)
  have hmap : IsScalarTower.toAlgHom R (affineChartRing R hi σ)
      (AddMonoidAlgebra R (N →+ ℤ)) = chartToTorus R hi σ := toAlgHom_eq_chartToTorus R hi σ
  simp only [toricLogForms, chartLogForms, Submodule.restrictScalars_mem, Submodule.mem_iInf,
    DeRham.mem_logForms_iff, hsmul]
  rw [hmap]

/-- `toricLogForms` is closed under the de Rham differential. -/
theorem d_mem_toricLogForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {p : ℕ}
    {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p} (hη : η ∈ toricLogForms R hi hσ p) :
    DeRham.d R _ p η ∈ toricLogForms R hi hσ (p + 1) := by
  rw [mem_toricLogForms_iff] at hη ⊢
  exact fun f hf ↦ ⟨(hη f hf).2, ⟨0, by simp⟩⟩

/-- When the boundary ideal of `σ` is principal generated by `f`, `toricLogForms` coincides with
`TauCeti.DeRham.logForms` along `f`. -/
theorem mem_toricLogForms_iff_mem_logForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    {f : affineChartRing R hi σ}
    (hf : Ideal.span {f} = ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    letI := chartToTorusAlgebra R hi σ
    haveI : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
      chartToTorusIsScalarTower R hi σ
    η ∈ toricLogForms R hi hσ p ↔
      η ∈ DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) f p := by
  let _ := chartToTorusAlgebra R hi σ
  have _ : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
    chartToTorusIsScalarTower R hi σ
  simp only [toricLogForms, chartLogForms, Submodule.restrictScalars_mem, Submodule.mem_iInf, ← hf]
  refine ⟨fun h ↦ h f (Ideal.mem_span_singleton_self f), fun h g hg ↦ ?_⟩
  have hd : (AlgHom.id R _ : affineChartRing R hi σ →ₐ[R] _) f ∣ g :=
    Ideal.mem_span_singleton.mp hg
  simpa only [DeRham.pullback_id_apply] using
    DeRham.pullback_mem_logForms_of_dvd (AlgHom.id R _) (AlgHom.id R _) rfl hd h

end ChartDefinition

section RegularChartHelper

variable {R : Type*} [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
  (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
  (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (eRay : Fin r ≃ ToricRay σ)
  [Algebra (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))]
  [IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))]
  (s : Finset (Fin (r + l)))
  (bΩ : Module.Basis (Fin (r + l)) (affineChartRing R hi σ)
    (KaehlerDifferential R (affineChartRing R hi σ)))
  (hs_D : ∀ k, KaehlerDifferential.D R (affineChartRing R hi σ)
    (regularChartCoord R hi hσ hb eRay (MvPolynomial.X k)) = bΩ k)
  [hloc : IsLocalization.Away
    (∏ j ∈ s, regularChartCoord R hi hσ hb eRay (MvPolynomial.X j))
    (AddMonoidAlgebra R (N →+ ℤ))]
  (hreg_x : ∀ k ∈ s,
    regularChartCoord R hi hσ hb eRay (MvPolynomial.X k) ∈
      nonZeroDivisors (affineChartRing R hi σ))
  (hcancel_x : ∀ k ∈ s, ∀ t ⊆ s, k ∉ t → ∀ y,
    regularChartCoord R hi hσ hb eRay (MvPolynomial.X k) ∣
      (∏ j ∈ t, regularChartCoord R hi hσ hb eRay (MvPolynomial.X j)) * y →
    regularChartCoord R hi hσ hb eRay (MvPolynomial.X k) ∣ y)

include hloc in
private theorem regularChart_dlogOne_inl (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (j : Fin r) :
    let k := Fin.castLE (Nat.le_add_right r l) j
    torusDlogOne R N (dualBasisInt (b.reindex
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm) k) =
      (DeRham.logFormsBasisOne (AddMonoidAlgebra R (N →+ ℤ)) bΩ
        (fun t ↦ regularChartCoord R hi hσ hb eRay (MvPolynomial.X t))
        s hs_D hreg_x hcancel_x k : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) := by
  intro k; have hks : k ∈ s := hs ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hcast : finSumFinEquiv.symm k = Sum.inl j := by
    simpa [k, Fin.castAdd] using finSumFinEquiv_symm_apply_castAdd (m := r) (n := l) j
  rw [DeRham.coe_logFormsBasisOne_of_mem _ _ _ _ _ _ hks, torusDlogOne_apply,
    dualBasisInt_reindex_coord, show (finSumFinEquiv.symm.trans _).symm.symm k =
      Sum.inl (eRay j) by simp [hcast]]
  congr 1; apply Units.ext
  rw [val_groupAlgebraUnit, IsUnit.unit_spec, halgT, regularChartCoord_X_castLE,
    boundaryCoordinate_def, ← coe_dualSemigroupCoord hi hσ hb (Sum.inl (eRay j))]
  rw [regularChartRingEquiv_symm_single, regularDualSemigroupEquiv_symm_apply_single_zero]
  exact (chartToTorus_single _ _ 1).symm

include hloc in
private theorem regularChart_dlogOne_inr (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (j : Fin l) :
    let k := Fin.natAdd r j
    torusDlogOne R N (dualBasisInt (b.reindex
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm) k) =
      (((regularChartUnit R hi hσ hb j)⁻¹ : (affineChartRing R hi σ)ˣ) :
        affineChartRing R hi σ) • (DeRham.logFormsBasisOne (AddMonoidAlgebra R (N →+ ℤ)) bΩ
          (fun t ↦ regularChartCoord R hi hσ hb eRay (MvPolynomial.X t))
          s hs_D hreg_x hcancel_x k : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) := by
  intro k; have hnot : k ∉ s := fun hm ↦ by
    obtain ⟨_, _, hj₀⟩ := Finset.mem_map.mp (hs ▸ hm); have := congrArg Fin.val hj₀
    dsimp [k] at this; omega
  rw [DeRham.coe_logFormsBasisOne_of_notMem _ _ _ _ _ _ hnot, torusDlogOne_apply,
    dualBasisInt_reindex_coord, show (finSumFinEquiv.symm.trans _).symm.symm k =
      Sum.inr j by simp [k, finSumFinEquiv_symm_apply_natAdd]]
  let m : N →+ ℤ := (dualSemigroupCoord hi hσ hb (Sum.inr j) : dualSemigroup hi σ)
  have hxk : regularChartCoord R hi hσ hb eRay (MvPolynomial.X k) =
      (regularChartUnit R hi hσ hb j : _) := by
    dsimp only [k]
    rw [regularChartCoord_X_natAdd]
    rw [regularChartRingEquiv_symm_single, regularDualSemigroupEquiv_symm_apply_zero_single]
    simp [regularChartUnit_val]
  have hu : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
      (regularChartUnit R hi hσ hb j : _) = (groupAlgebraUnit R m : _) := by
    rw [halgT]; simp [regularChartUnit_val, m]
  have hpull : DeRham.pullback (IsScalarTower.toAlgHom R (affineChartRing R hi σ)
        (AddMonoidAlgebra R (N →+ ℤ))) 1 (exteriorPower.ιMulti _ 1 fun _ ↦ bΩ k) =
      (regularChartUnit R hi hσ hb j : affineChartRing R hi σ) •
        DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (groupAlgebraUnit R m) := by
    rw [← IsScalarTower.algebraMap_smul (AddMonoidAlgebra R (N →+ ℤ))
        (regularChartUnit R hi hσ hb j : affineChartRing R hi σ),
      hu, DeRham.unit_smul_dlogForm, DeRham.pullback_ιMulti]
    congr 1; funext i₀; rw [Fin.eq_zero i₀, Function.comp_apply, ← hs_D k, hxk,
      KaehlerDifferential.mapSemilinear_D]
    rw [IsScalarTower.toAlgHom_apply, hu]
    -- The differential of a group-algebra unit uses its underlying monomial.
    rfl
  rw [hpull, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  dsimp only [m]; rw [coe_dualSemigroupCoord hi hσ hb (Sum.inr j)]

include bΩ hs_D hloc hreg_x hcancel_x in
private noncomputable def regularChart_logFormsOneEquiv (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) :
    {e1 : (affineChartRing R hi σ ⊗[ℤ] (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
        DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
          (∏ j ∈ s, regularChartCoord R hi hσ hb eRay (MvPolynomial.X j)) 1 //
      ∀ m : N →+ ℤ, (e1 (1 ⊗ₜ m) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) =
        torusDlogOne R N m} := by
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ hb eRay (MvPolynomial.X k)
  let bM := dualBasisInt (b.reindex
    (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm)
  let bLog1 := DeRham.logFormsBasisOne T bΩ x s hs_D hreg_x hcancel_x
  let uLog := Fin.append (fun _ : Fin r ↦ (1 : Aˣ)) (regularChartUnit R hi hσ hb)
  have hu (k : Fin (r + l)) : torusDlogOne R N (bM k) =
      (((uLog k)⁻¹ : Aˣ) : A) • (bLog1 k : DeRham.Forms R T 1) := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · simp only [uLog, Fin.append_left, inv_one, Units.val_one, one_smul]
      exact regularChart_dlogOne_inl hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT j
    · simp only [uLog, Fin.append_right]
      exact regularChart_dlogOne_inr hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT j
  let e1 := (bM.baseChange A).equiv (bLog1.unitsSMul fun k ↦ (uLog k)⁻¹) (Equiv.refl _)
  let f := (DeRham.logForms R A T (∏ j ∈ s, x j) 1).subtype.comp e1.toLinearMap
  have he1 : (LinearMap.liftBaseChangeEquiv A).symm f = torusDlogOne R N := bM.ext fun k ↦ by
    simp only [LinearMap.liftBaseChangeEquiv_symm_apply, f, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]
    rw [← Module.Basis.baseChange_apply,
      show e1 ((bM.baseChange A) k) = (bLog1.unitsSMul fun j ↦ (uLog j)⁻¹) k from
        Module.Basis.equiv_apply _ _ _ _, Module.Basis.unitsSMul_apply,
      Units.smul_def, Submodule.coe_smul_of_tower, ← hu k]
  exact ⟨e1, fun m ↦ by
    simpa only [LinearMap.liftBaseChangeEquiv_symm_apply, f, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap] using LinearMap.congr_fun he1 m⟩

include bΩ hs_D hloc hreg_x hcancel_x in
private noncomputable def regularChart_logFormsEquiv_of_basis (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (p : ℕ) :
    {e : (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
        DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
          (∏ j ∈ s, regularChartCoord R hi hσ hb eRay (MvPolynomial.X j)) p //
      ∀ z, (e z : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
        torusLogMap R N p (AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
          (chartToTorus R hi σ).toLinearMap z)} := by
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ hb eRay (MvPolynomial.X k)
  obtain ⟨e1, he1⟩ := regularChart_logFormsOneEquiv hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT
  let eMap := LinearEquiv.exteriorPower (R := A) (M := A ⊗[ℤ] (N →+ ℤ))
    (N := ↥(DeRham.logForms R A T (∏ j ∈ s, x j) 1)) e1 p
  let eAll := (exteriorPower.baseChangeEquiv ℤ (N →+ ℤ) A p).trans
    (eMap.trans (DeRham.exteriorPowerLogFormsEquiv T bΩ x s hs_D hreg_x hcancel_x p))
  have hgen : ∀ (a : A) (v : Fin p → N →+ ℤ),
      (eAll (a ⊗ₜ exteriorPower.ιMulti ℤ p v) : DeRham.Forms R T p) =
        chartToTorus R hi σ a • torusDlog R N p (exteriorPower.ιMulti ℤ p v) := fun a v ↦ by
    apply Subtype.ext
    dsimp only [eAll, LinearEquiv.trans_apply]
    rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, map_smul,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul T a, halgT]
    rw [LinearEquiv.exteriorPower_apply_ιMulti, DeRham.coe_exteriorPowerLogFormsEquiv_ιMulti,
      Submodule.coe_smul_of_tower, coe_torusDlog_ιMulti]
    exact congrArg (chartToTorus R hi σ a • ·) <| congrArg List.prod <|
      List.ext_getElem (by simp) fun k _ _ ↦ by simp [he1]
  let f := AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
    (chartToTorus R hi σ).toLinearMap
  have he (z : A ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :
      (eAll z : DeRham.Forms R T p) = torusLogMap R N p (f z) := by
    induction z using TensorProduct.inductionOn_tmul_ιMulti with
    | tmul a v =>
      simpa only [f, AlgebraTensorModule.rTensor_tmul, torusLogMap_tmul,
        AlgHom.toLinearMap_apply] using hgen a v
    | add z w hz hw =>
      rw [eAll.map_add, Submodule.coe_add, f.map_add, (torusLogMap R N p).map_add, hz, hw]
  exact ⟨eAll, he⟩

end RegularChartHelper

section RegularChart

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}

private noncomputable def regularChartLogEquivData (hσ : IsRegularCone i σ) (p : ℕ) :
    letI := chartToTorusAlgebra R hi σ
    {e : (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
        chartLogForms R hi hσ.toIsToricCone p //
      ∀ z, (e z : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
        torusLogMap R N p (AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
          (chartToTorus R hi σ).toLinearMap z)} := by classical
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite _
  let l := hσ.exists_basis_sum.choose
  let b := hσ.exists_basis_sum.choose_spec.choose
  have hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)) :=
    hσ.exists_basis_sum.choose_spec.choose_spec
  let r := Fintype.card (ToricRay σ); let eRay := (Fintype.equivFin (ToricRay σ)).symm
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k)
  let s := boundaryIndexSet r l
  let _ := chartToTorusAlgebra R hi σ
  have _ : IsScalarTower R A T := chartToTorusIsScalarTower R hi σ
  let _ := (regularChartCoord R hi hσ.toIsToricCone hb eRay).toRingHom.toAlgebra
  have _ : IsScalarTower R (MvPolynomial (Fin (r + l)) R) A :=
    IsScalarTower.of_algHom (regularChartCoord R hi hσ.toIsToricCone hb eRay)
  have _ : Algebra.Etale (MvPolynomial (Fin (r + l)) R) A :=
    RingHom.etale_algebraMap.mp (etale_regularChartCoord R hi hσ.toIsToricCone hb eRay)
  let bΩ := TauCeti.kaehlerBasisOfFormallyEtale R (MvPolynomial (Fin (r + l)) R) A
    (KaehlerDifferential.mvPolynomialBasis R (Fin (r + l)))
  have hs_D (k) : KaehlerDifferential.D R A (x k) = bΩ k := by
    simp only [bΩ, TauCeti.kaehlerBasisOfFormallyEtale_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, x]
    exact (KaehlerDifferential.map_D R R (MvPolynomial (Fin (r + l)) R) A (MvPolynomial.X k)).symm
  have hp : ∏ k ∈ s, x k = regularChartCoord R hi hσ.toIsToricCone hb eRay
      (∏ j : Fin r, MvPolynomial.X (Fin.castLE (Nat.le_add_right r l) j)) := by
    simp [s, boundaryIndexSet, x, map_prod]
  have hf : Ideal.span {∏ k ∈ s, x k} =
      ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ.toIsToricCone R ρ := by
    rw [hp]; exact regularChart_boundary_span_eq R hi hσ.toIsToricCone hb eRay
  have _ : IsLocalization.Away (∏ k ∈ s, x k) T := by
    rw [hp]; exact isLocalization_away_boundary_regular R hi hσ.toIsToricCone hb eRay
  have hr : ∀ k ∈ s, x k ∈ nonZeroDivisors A := fun _ hk ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    simp only [x, Fin.coe_castLEEmb]
    rw [regularChartCoord_X_castLE, ← MulEquivClass.map_nonZeroDivisors
      (regularChartRingEquiv R hi hσ.toIsToricCone hb).symm.toRingEquiv]
    exact ⟨_, boundaryCoordinate_def (R := R) (Q := Fin l →₀ ℤ) (eRay j) ▸
      TauCeti.AddMonoidAlgebra.single_mem_nonZeroDivisors_iff.mpr (one_mem _), rfl⟩
  have hc : ∀ k ∈ s, ∀ t ⊆ s, k ∉ t → ∀ y, x k ∣ (∏ j ∈ t, x j) * y → x k ∣ y :=
    fun _ hk _ ht hkt _ h ↦ regularChartCoord_cancel_prod R hi hσ.toIsToricCone hb eRay hk ht hkt h
  obtain ⟨eAll, heAll⟩ :=
    regularChart_logFormsEquiv_of_basis hσ.toIsToricCone hb eRay s bΩ hs_D hr hc rfl rfl p
  have hm := mem_toricLogForms_iff_mem_logForms hσ.toIsToricCone hf p
  refine ⟨eAll.trans (LinearEquiv.ofEq _ _ (Submodule.ext fun z ↦ (hm z).symm)), fun z ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact heAll z

/-- Every form in the image of `torusDlog` lies in `toricLogForms` on every regular cone. -/
theorem torusDlog_mem_toricLogForms (hσ : IsRegularCone i σ) (p : ℕ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusDlog R N p ω ∈ toricLogForms R hi hσ.toIsToricCone p := by
  obtain ⟨e, he⟩ := regularChartLogEquivData R hi hσ p
  have h := he (1 ⊗ₜ ω)
  rw [AlgebraTensorModule.rTensor_tmul, torusLogMap_tmul, AlgHom.toLinearMap_apply,
    map_one, one_smul] at h
  exact h ▸ (e (1 ⊗ₜ ω)).property

/-- Logarithmic forms on a regular cone are free over the affine chart ring. -/
noncomputable def toricChartLogEquiv (hσ : IsRegularCone i σ) (p : ℕ) :
    letI := chartToTorusAlgebra R hi σ
    (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
      chartLogForms R hi hσ.toIsToricCone p :=
  (regularChartLogEquivData R hi hσ p).val

theorem coe_toricChartLogEquiv_apply (hσ : IsRegularCone i σ) (p : ℕ)
    (z : affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :
    (toricChartLogEquiv R hi hσ p z).val =
      torusLogMap R N p (AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
        (chartToTorus R hi σ).toLinearMap z) :=
  (regularChartLogEquivData R hi hσ p).property z

@[simp] theorem coe_toricChartLogEquiv_tmul (hσ : IsRegularCone i σ) (p : ℕ)
    (a : affineChartRing R hi σ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    (toricChartLogEquiv R hi hσ p (a ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
      chartToTorus R hi σ a • torusDlog R N p ω := by
  rw [coe_toricChartLogEquiv_apply, AlgebraTensorModule.rTensor_tmul,
    AlgHom.toLinearMap_apply, torusLogMap_tmul]

@[simp] theorem toricLogForms_bot_eq_top (p : ℕ) :
    toricLogForms R hi (isRegularCone_bot hi).toIsToricCone p = ⊤ := by
  let eBot := AddMonoidAlgebra.domCongr R R (denseTorusDualEquiv hi)
  have hcomp : (chartToTorus R hi ⊥).comp eBot.symm.toAlgHom = AlgHom.id R _ := by
    rw [chartToTorus_bot_eq]
    exact eBot.comp_symm
  refine le_antisymm le_top fun η _ ↦ (mem_toricLogForms_iff _ _ _).mpr fun f _ ↦
    ⟨⟨DeRham.pullback eBot.symm.toAlgHom p (chartToTorus R hi ⊥ f • η),
        by rw [← DeRham.pullback_comp_apply, hcomp, DeRham.pullback_id_apply]⟩,
      ⟨DeRham.pullback eBot.symm.toAlgHom (p + 1) (chartToTorus R hi ⊥ f • DeRham.d R _ p η),
        by rw [← DeRham.pullback_comp_apply, hcomp, DeRham.pullback_id_apply]⟩⟩

private theorem pullback_torusDlogOne_basis {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (N →+ ℤ)) (i : Fin n) :
    let e := AddMonoidAlgebra.domCongr R R b.repr.toAddEquiv
    KaehlerDifferential.mapSemilinear e.toAlgHom
      (exteriorPower.oneEquiv _ _ (torusDlogOne R N (b i))) =
      LaurentRing.dlogBasis R (Fin n) i := by
  intro e
  have he : Units.map e.toAlgHom.toMonoidHom (groupAlgebraUnit R (b i)) =
      LaurentRing.unitX i := by
    apply Units.ext
    rw [Units.coe_map, val_groupAlgebraUnit, LaurentRing.val_unitX, LaurentRing.X_def]
    exact (AddMonoidAlgebra.domCongr_single b.repr.toAddEquiv (b i) (1 : R)).trans
      (congrArg (fun m ↦ AddMonoidAlgebra.single m (1 : R)) (b.repr_self i))
  rw [← DeRham.oneEquiv_pullback, torusDlogOne_apply, DeRham.pullback_dlogForm, he,
    DeRham.oneEquiv_dlogForm, LaurentRing.dlogBasis_apply, LaurentRing.dlog_eq_logDeriv]

private theorem pullback_bijective_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (p : ℕ) :
    Function.Bijective (DeRham.pullback e.toAlgHom p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨DeRham.pullback e.symm.toAlgHom p, ?_, ?_⟩
  · intro v
    rw [← DeRham.pullback_comp_apply, e.symm_comp, DeRham.pullback_id_apply]
  · intro v
    rw [← DeRham.pullback_comp_apply, e.comp_symm, DeRham.pullback_id_apply]

/-- The logarithmic map identifies exterior powers of the character lattice with torus forms. -/
theorem torusLogMap_bijective (N : Type*) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : ℕ) : Function.Bijective (torusLogMap R N p) := by
  let b := dualBasisInt (Module.finBasis ℤ N)
  let e := AddMonoidAlgebra.domCongr R R b.repr.toAddEquiv
  let T := AddMonoidAlgebra R (N →+ ℤ)
  let L := LaurentRing R (Fin (Module.finrank ℤ N))
  let B := b.exteriorPower p
  let C := (LaurentRing.dlogBasis R (Fin (Module.finrank ℤ N))).exteriorPower p
  let φ := AlgebraTensorModule.congr e.toLinearEquiv (LinearEquiv.refl ℤ (⋀[ℤ]^p (N →+ ℤ)))
  let ψ := (B.baseChange L).equiv C (Equiv.refl _)
  apply (Function.Bijective.of_comp_iff' (pullback_bijective_of_equiv R e p) _).mp
  have hb (i : Set.powersetCard (Fin (Module.finrank ℤ N)) p) :
      DeRham.pullback e.toAlgHom p (torusDlog R N p (B i)) = C i := by
    rw [show B i = _ from exteriorPower.basis_apply ℤ p b i,
      show C i = _ from exteriorPower.basis_apply L p (LaurentRing.dlogBasis R _) i,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, torusDlog_ιMulti,
      DeRham.pullback_ιMulti]
    exact congrArg (exteriorPower.ιMulti L p) (funext fun k ↦ pullback_torusDlogOne_basis R b _)
  convert ψ.bijective.comp φ.bijective using 1
  funext x
  rw [← (B.baseChange T).sum_repr x]
  simp only [Function.comp_apply]
  rw [map_sum (torusLogMap R N p), map_sum (DeRham.pullback e.toAlgHom p)]
  -- Project the two equivalences to additive maps so both sums use the same scalar restriction.
  change _ = ψ.toLinearMap.toAddMonoidHom (φ.toLinearMap.toAddMonoidHom (∑ i,
    ((B.baseChange T).repr x i) • B.baseChange T i))
  rw [map_sum φ.toLinearMap.toAddMonoidHom, map_sum ψ.toLinearMap.toAddMonoidHom]
  change _ = ∑ i, ψ (φ (((B.baseChange T).repr x i) • B.baseChange T i))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Module.Basis.baseChange_apply, torusLogMap_tmul, one_smul, map_smulₛₗ, hb]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [φ, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  have hψ := Module.Basis.equiv_apply (B.baseChange L) i C (Equiv.refl _)
  rw [Module.Basis.baseChange_apply] at hψ
  let c := e (((B.baseChange T).repr x) i)
  rw [show (e.toLinearEquiv _) ⊗ₜ[ℤ] B i = c • (1 ⊗ₜ[ℤ] B i : L ⊗[ℤ] _) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl]
  exact (congrArg (fun y ↦ (c : L) • y) hψ.symm).trans
    (ψ.toLinearMap.map_smul' (c : L) (1 ⊗ₜ[ℤ] B i)).symm

/-- **Differential forms on an algebraic torus**: for any finite free lattice `N` and any
commutative ring `R`, `R[M] ⊗[ℤ] ⋀[ℤ]^p M ≃ₗ[R[M]] Ω^p(R[M]/R)`. -/
noncomputable def torusFormsEquiv (N : Type*) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : ℕ) :
    (AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[AddMonoidAlgebra R (N →+ ℤ)]
      DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  LinearEquiv.ofBijective _ (torusLogMap_bijective R N p)

@[simp] theorem torusFormsEquiv_tmul {N : Type*} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : ℕ) (a : AddMonoidAlgebra R (N →+ ℤ)) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusFormsEquiv R N p (a ⊗ₜ ω) = a • torusDlog R N p ω := by simp [torusFormsEquiv]

theorem torusFormsEquiv_apply [Module.Free ℤ N] [Module.Finite ℤ N] (p : ℕ)
    (z : AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :
    torusFormsEquiv R N p z = torusLogMap R N p z := by
  rw [torusFormsEquiv, LinearEquiv.ofBijective_apply]

theorem toricChartLogEquiv_toTorus
    (hσ : IsRegularCone i σ) (p : ℕ) (z : affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :
    letI := hi.free
    letI := hi.finite
    (toricChartLogEquiv R hi hσ p z).val =
      torusFormsEquiv R N p (AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
        (chartToTorus R hi σ).toLinearMap z) := by
  let _ := hi.free
  let _ := hi.finite
  rw [torusFormsEquiv_apply]
  exact coe_toricChartLogEquiv_apply R hi hσ p z

end RegularChart

section GlobalSections

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- The intersection of chart logarithmic forms for a nonempty fan. For regular fans this
models global logarithmic forms with poles along the toric boundary. -/
noncomputable def fanLogForms (Φ : Fan i) [Nonempty Φ.cones] (p : ℕ) :
    Submodule R (DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :=
  ⨅ σ : Φ.cones, toricLogForms R Φ.lattice (Φ.isToricCone σ.property) p

variable {R}
@[simp] theorem mem_fanLogForms_iff (Φ : Fan i) [Nonempty Φ.cones] (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    η ∈ fanLogForms R Φ p ↔
      ∀ σ (hσ : σ ∈ Φ.cones), η ∈ toricLogForms R Φ.lattice (Φ.isToricCone hσ) p := by
  simp [fanLogForms, Subtype.forall]
/-- The differential preserves logarithmic forms on every nonempty fan. -/
theorem d_mem_fanLogForms {Φ : Fan i} [Nonempty Φ.cones] {p : ℕ}
    {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p} (hη : η ∈ fanLogForms R Φ p) :
    DeRham.d R _ p η ∈ fanLogForms R Φ (p + 1) :=
  (mem_fanLogForms_iff Φ (p + 1) _).2 fun σ hσ ↦
    d_mem_toricLogForms (Φ.isToricCone hσ) ((mem_fanLogForms_iff Φ p _).1 hη σ hσ)
/-- Character forms extend across all charts of a nonempty regular fan. -/
theorem torusDlog_mem_fanLogForms {Φ : Fan i} [Nonempty Φ.cones] (hreg : Φ.IsRegular) (p : ℕ)
    (ω : ⋀[ℤ]^p (N →+ ℤ)) : torusDlog R N p ω ∈ fanLogForms R Φ p :=
  (mem_fanLogForms_iff Φ p _).2 fun σ hσ ↦
    torusDlog_mem_toricLogForms R Φ.lattice (Fan.isRegular_iff.mp hreg σ hσ) p ω

private noncomputable def fanLogFormsMap (R : Type*) [CommRing R] {Φ : Fan i} [Nonempty Φ.cones]
    (hreg : Φ.IsRegular) (p : ℕ) : (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[R] fanLogForms R Φ p :=
  (toricGlobalLogMap R N p).codRestrict (fanLogForms R Φ p) fun z ↦ by
    have h : LinearMap.range (toricGlobalLogMap R N p) ≤ fanLogForms R Φ p := by
      rw [toricGlobalLogMap, LinearMap.range_liftBaseChange, Submodule.span_le]
      rintro _ ⟨ω, rfl⟩
      exact torusDlog_mem_fanLogForms hreg p ω
    exact h ⟨z, rfl⟩

private theorem fanLogFormsMap_injective {Φ : Fan i} [Nonempty Φ.cones] (hreg : Φ.IsRegular)
    (p : ℕ) :
    Function.Injective (fanLogFormsMap R hreg p) := by
  have _ : Module.Free ℤ N := Φ.lattice.free; have _ : Module.Finite ℤ N := Φ.lattice.finite
  let b := (dualBasisInt (Module.finBasis ℤ N)).exteriorPower p
  have h := (torusLogMap_bijective R N p).1
  have hT := (LinearMap.liftBaseChange_injective_iff (A := AddMonoidAlgebra R (N →+ ℤ))
    (torusDlog R N p) b).mp h
  rw [fanLogFormsMap, LinearMap.injective_codRestrict_iff, toricGlobalLogMap]
  exact (LinearMap.liftBaseChange_injective_iff (A := R) (torusDlog R N p) b).mpr
    (hT.restrict_scalars' R)

private theorem repr_mem_range_chartToTorus_of_mem_toricLogForms
    [Module.Free ℤ N] [Module.Finite ℤ N] {ι : Type*} {σ : PointedCone ℝ V}
    {hi : IsIntegralLattice i} (regσ : IsRegularCone i σ) {p : ℕ}
    (bP : Module.Basis ι ℤ (⋀[ℤ]^p (N →+ ℤ)))
    {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p}
    (hη : η ∈ toricLogForms R hi regσ.toIsToricCone p) (I : ι) :
    (bP.baseChange (AddMonoidAlgebra R (N →+ ℤ))).repr ((torusFormsEquiv R N p).symm η) I ∈
      Set.range (chartToTorus R hi σ) := by
    let w := (torusFormsEquiv R N p).symm η
    obtain ⟨zσ, hzσ⟩ := (toricChartLogEquiv R hi regσ p).surjective
      ⟨η, hη⟩
    have hc := toricChartLogEquiv_toTorus R hi regσ p zσ
    have hr := fun z ↦ bP.map_baseChange_repr
      ((chartToTorus R hi σ).toLinearMap.restrictScalars ℤ) z I
    have hEq : AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ))
        (chartToTorus R hi σ).toLinearMap zσ = w :=
      (torusFormsEquiv R N p).injective (hc.symm.trans ((congrArg Subtype.val hzσ).trans
        ((torusFormsEquiv R N p).apply_symm_apply η).symm))
    have hrepr := hr zσ
    rw [← LinearMap.rTensor_def, ← AlgebraTensorModule.restrictScalars_rTensor,
      LinearMap.restrictScalars_apply] at hrepr
    exact ⟨_, hrepr.trans (congrArg (fun z ↦ (bP.baseChange _).repr z I) hEq)⟩

private theorem fanLogFormsMap_surjective {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete)
    (p : ℕ) : letI := hcomp.nonempty_cones
      Function.Surjective (fanLogFormsMap R hreg p) := by
  let _ := hcomp.nonempty_cones
  have _ : Module.Free ℤ N := Φ.lattice.free; have _ : Module.Finite ℤ N := Φ.lattice.finite
  intro ⟨η, hη⟩
  let b := Module.finBasis ℤ N
  let bP := (dualBasisInt b).exteriorPower p
  let _ : Fintype (Set.powersetCard (Fin (Module.finrank ℤ N)) p) := Fintype.ofFinite _
  let w := (torusFormsEquiv R N p).symm η
  let c I := (bP.baseChange (AddMonoidAlgebra R (N →+ ℤ))).repr w I
  have hc_range : ∀ σ (_ : σ ∈ Φ.cones) I, c I ∈ Set.range (chartToTorus R Φ.lattice σ) :=
    fun σ hσ ↦ repr_mem_range_chartToTorus_of_mem_toricLogForms
      (Fan.isRegular_iff.mp hreg σ hσ) bP ((mem_fanLogForms_iff Φ p η).1 hη σ hσ)
  have hc_const (I) : c I = algebraMap R _ ((c I).coeff 0) := by
    ext m; by_cases hm : m = 0
    · subst hm; simp [Algebra.algebraMap_eq_smul_one, one_def]
    · rw [coeff_eq_zero_of_forall_cone_mem_range hcomp (fun σ hσ ↦ hc_range σ hσ I) hm]
      simp [Algebra.algebraMap_eq_smul_one, one_def, hm]
  refine ⟨∑ I, ((c I).coeff 0) ⊗ₜ bP I, Subtype.ext ?_⟩; rw [map_sum, Submodule.coe_sum]
  calc ∑ I, ((fanLogFormsMap R hreg p) (((c I).coeff 0) ⊗ₜ bP I)).val
      = ∑ I, c I • torusDlog R N p (bP I) := Finset.sum_congr rfl fun I _ ↦ by
          rw [fanLogFormsMap, LinearMap.codRestrict_apply, toricGlobalLogMap_tmul,
            ← IsScalarTower.algebraMap_smul (AddMonoidAlgebra R (N →+ ℤ)), ← hc_const I]
    _ = (torusFormsEquiv R N p).toLinearMap (∑ I, c I ⊗ₜ bP I) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun I _ ↦ (torusFormsEquiv_tmul R p _ _).symm
    _ = η := by
          rw [show ∑ I, c I ⊗ₜ bP I = w from by simpa only [c, Module.Basis.baseChange_apply,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
              (bP.baseChange (AddMonoidAlgebra R (N →+ ℤ))).sum_repr w]
          exact (torusFormsEquiv R N p).apply_symm_apply η

variable (R)

/-- **Global logarithmic forms on a complete regular toric variety** (Hacking–Keel, §3.1):
`R ⊗[ℤ] ⋀[ℤ]^p M ≃ₗ[R] fanLogForms R Φ p`. -/
noncomputable def fanLogFormsEquiv {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete)
    (p : ℕ) : letI := hcomp.nonempty_cones
      (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[R] fanLogForms R Φ p :=
  letI := hcomp.nonempty_cones
  LinearEquiv.ofBijective (fanLogFormsMap R hreg p)
    ⟨fanLogFormsMap_injective hreg p, fanLogFormsMap_surjective hreg hcomp p⟩

theorem coe_fanLogFormsEquiv_apply {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (p : ℕ) (z : R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :
    (fanLogFormsEquiv R hreg hcomp p z).val = toricGlobalLogMap R N p z := by
  let _ := hcomp.nonempty_cones
  have h := LinearEquiv.ofBijective_apply (fanLogFormsMap R hreg p)
    (hf := ⟨fanLogFormsMap_injective hreg p, fanLogFormsMap_surjective hreg hcomp p⟩) z
  exact (congrArg Subtype.val h).trans
    (LinearMap.codRestrict_apply (fanLogForms R Φ p) (toricGlobalLogMap R N p) z)

@[simp] theorem coe_fanLogFormsEquiv_tmul {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete)
    (p : ℕ) (r : R) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    (fanLogFormsEquiv R hreg hcomp p (r ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
      r • torusDlog R N p ω := by simp [fanLogFormsEquiv, fanLogFormsMap]
variable {R}

/-- Every global logarithmic `p`-form on a complete regular toric variety is closed. -/
theorem d_eq_zero_of_mem_fanLogForms {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete)
    {p : ℕ} {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p}
    (hη : letI := hcomp.nonempty_cones; η ∈ fanLogForms R Φ p) :
    DeRham.d R _ p η = 0 := by
  let _ := hcomp.nonempty_cones
  obtain ⟨z, hz⟩ := (fanLogFormsEquiv R hreg hcomp p).surjective ⟨η, hη⟩
  have hker : LinearMap.range (toricGlobalLogMap R N p) ≤ LinearMap.ker (DeRham.d R _ p) := by
    rw [toricGlobalLogMap, LinearMap.range_liftBaseChange, Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    exact LinearMap.mem_ker.mpr (d_torusDlog (R := R) (N := N) p ω)
  exact LinearMap.mem_ker.mp (hker ⟨z, (coe_fanLogFormsEquiv_apply R hreg hcomp p z).symm.trans
    (congrArg Subtype.val hz)⟩)

/-- Interpreting fan logarithmic forms as global sections gives the rank formula
`finrank R H⁰(X_Φ, Ω^p(log D)) = (finrank ℤ N).choose p`. -/
theorem finrank_fanLogForms [StrongRankCondition R] {Φ : Fan i}
    (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (p : ℕ) :
    letI := hcomp.nonempty_cones
    Module.finrank R (fanLogForms R Φ p) = (Module.finrank ℤ N).choose p := by
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  let _ := Φ.lattice.dual.free
  let _ := Φ.lattice.dual.finite
  rw [(fanLogFormsEquiv R hreg hcomp p).symm.finrank_eq, Module.finrank_baseChange,
    exteriorPower.finrank_eq, (addMonoidHomLequivInt ℤ).finrank_eq, Module.finrank_linearMap_self]

end GlobalSections

section VolumeForm

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {n : ℕ}

/-- The canonical toric volume form `dz₁/z₁ ∧ ⋯ ∧ dzₙ/zₙ` attached to a basis of `N`. -/
noncomputable def toricVolumeForm (b : Module.Basis (Fin n) ℤ N) :
    DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) n :=
  torusDlog R N n (exteriorPower.ιMulti ℤ n fun k ↦ (b.coord k).toAddMonoidHom)

/-- The canonical torus volume form extends logarithmically across a regular affine toric chart. -/
theorem toricVolumeForm_mem_toricLogForms (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) (b : Module.Basis (Fin n) ℤ N) :
    toricVolumeForm R b ∈ toricLogForms R hi hσ.toIsToricCone n :=
  torusDlog_mem_toricLogForms R hi hσ n _
/-- The torus volume form extends logarithmically to any nonempty regular fan. -/
theorem toricVolumeForm_mem_fanLogForms {Φ : Fan i} [Nonempty Φ.cones] (hreg : Φ.IsRegular)
    (b : Module.Basis (Fin n) ℤ N) : toricVolumeForm R b ∈ fanLogForms R Φ n :=
  torusDlog_mem_fanLogForms hreg n _

/-- On a complete regular fan, global logarithmic top forms are `R • toricVolumeForm R b`. -/
noncomputable def fanLogFormsTopEquiv {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete)
    (b : Module.Basis (Fin n) ℤ N) : letI := hcomp.nonempty_cones
      R ≃ₗ[R] fanLogForms R Φ n :=
  (AlgebraTensorModule.rid ℤ R R).symm.trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl R R)
        (dualBasisInt b).exteriorPowerTopEquiv.symm).trans
      (fanLogFormsEquiv R hreg hcomp n))

@[simp] theorem coe_fanLogFormsTopEquiv_apply {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (b : Module.Basis (Fin n) ℤ N) (r : R) :
    (fanLogFormsTopEquiv R hreg hcomp b r : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) n) =
      r • toricVolumeForm R b := by
  simp only [fanLogFormsTopEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.rid_symm_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, coe_fanLogFormsEquiv_tmul,
    Module.Basis.exteriorPowerTopEquiv_symm_apply, one_smul, toricVolumeForm]
  congr 2
  exact congrArg (exteriorPower.ιMulti ℤ n) (funext (dualBasisInt_apply b))

end VolumeForm


end TauCeti.Toric
