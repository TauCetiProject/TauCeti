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
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Point
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import Mathlib.Algebra.MonoidAlgebra.Division
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.LinearAlgebra.Basis.Semilinear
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

For a fan `Φ`, intersecting over all cones defines global logarithmic forms `fanLogForms R Φ p`.
When `Φ` is regular and complete, they are canonically `R ⊗[ℤ] ⋀[ℤ]^p M` and all closed; in top
degree a basis of `N` produces the volume form `toricVolumeForm`. The module concludes with checks
on `ℙ¹`, in characteristic `p`, and for the rank-zero fan `pointFan`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2,
  Example 2-5 and §3.1.
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.2)–(3.1.3).
* W. Fulton, *Introduction to Toric Varieties*, §§3.1, 4.3.
-/

public section

open AddMonoidAlgebra TensorProduct
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

section TorusDlog

variable (R : Type*) [CommRing R] {N : Type*} [AddCommGroup N]

/-- The monomial unit `z^m` in the torus coordinate ring `R[N →+ ℤ]`. -/
noncomputable def torusCharacterUnit (m : N →+ ℤ) : (AddMonoidAlgebra R (N →+ ℤ))ˣ :=
  AddMonoidAlgebra.unitsSingle (1, Multiplicative.ofAdd (toAddUnits m))

@[simp] theorem coe_torusCharacterUnit (m : N →+ ℤ) :
    (torusCharacterUnit R m : AddMonoidAlgebra R (N →+ ℤ)) = single m 1 := by
  simp [torusCharacterUnit]

@[simp] theorem torusCharacterUnit_zero : torusCharacterUnit R (0 : N →+ ℤ) = 1 :=
  Units.ext (by simp [one_def])
@[simp] theorem torusCharacterUnit_add (m₁ m₂ : N →+ ℤ) :
    torusCharacterUnit R (m₁ + m₂) = torusCharacterUnit R m₁ * torusCharacterUnit R m₂ :=
  Units.ext (by simp [single_mul_single])
@[simp] theorem torusCharacterUnit_neg (m : N →+ ℤ) :
    torusCharacterUnit R (-m) = (torusCharacterUnit R m)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← torusCharacterUnit_add])

variable (N)

/-- The logarithmic differential map `M →ₗ[ℤ] Ω¹(R[M]/R)`, sending `m` to `d(z^m)/z^m`. -/
noncomputable def torusDlogOne :
    (N →+ ℤ) →ₗ[ℤ] DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1 := AddMonoidHom.toIntLinearMap
    { toFun := fun m ↦ DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (torusCharacterUnit R m)
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }

variable {R N}
@[simp] theorem torusDlogOne_apply (m : N →+ ℤ) :
    torusDlogOne R N m =
      DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (torusCharacterUnit R m) := (rfl)
theorem d_torusDlogOne (m : N →+ ℤ) :
    DeRham.d R (AddMonoidAlgebra R (N →+ ℤ)) 1 (torusDlogOne R N m) = 0 := DeRham.d_dlogForm _

/-- In characteristic `p`, `d(z^{pm})/z^{pm} = 0`. -/
theorem torusDlogOne_nsmul_eq_zero_of_charP (p : ℕ) [CharP R p] (m : N →+ ℤ) :
    torusDlogOne R N (p • m) = 0 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (AddMonoidAlgebra R (N →+ ℤ)),
    ← map_natCast (algebraMap R _), CharP.cast_eq_zero R p, map_zero, zero_smul]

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
@[simp] theorem coe_torusDlog_ιMulti (p : ℕ) (m : Fin p → (N →+ ℤ)) :
    ((torusDlog R N p (exteriorPower.ιMulti ℤ p m) :
        DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
      ExteriorAlgebra (AddMonoidAlgebra R (N →+ ℤ))
        (KaehlerDifferential R (AddMonoidAlgebra R (N →+ ℤ)))) =
      (List.ofFn fun k ↦ ((torusDlogOne R N (m k) :
        DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) :
          ExteriorAlgebra (AddMonoidAlgebra R (N →+ ℤ))
            (KaehlerDifferential R (AddMonoidAlgebra R (N →+ ℤ))))).prod := by
  have h1 : torusDlog R N p (exteriorPower.ιMulti ℤ p m) =
      exteriorPower.ιMulti (AddMonoidAlgebra R (N →+ ℤ)) p
        (fun k ↦ exteriorPower.oneEquiv _ _ (torusDlogOne R N (m k))) := by
    change exteriorPower.restrictScalars ℤ _ _ p (exteriorPower.map p _ _) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.restrictScalars_ιMulti]; rfl
  rw [h1, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  congr 1; exact List.ext_getElem (by simp) fun k _ _ ↦ by simp

theorem torusDlog_one (m : N →+ ℤ) :
    torusDlog R N 1 (exteriorPower.ιMulti ℤ 1 ![m]) = torusDlogOne R N m :=
  Subtype.ext (by simp [List.ofFn_succ])

/-- Every torus-invariant logarithmic form is closed under the de Rham differential. -/
@[simp] theorem d_torusDlog (p : ℕ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    DeRham.d R (AddMonoidAlgebra R (N →+ ℤ)) p (torusDlog R N p ω) = 0 := by
  refine Submodule.span_induction (fun _ ⟨m, hm⟩ ↦ hm ▸ Subtype.ext ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h ↦ by simp [h])
    (exteriorPower.mem_span_ιMulti ω)
  rw [DeRham.coe_d, ZeroMemClass.coe_zero, coe_torusDlog_ιMulti]
  refine (TauCeti.KaehlerDeRham.isDGAlgebra R _).mem_cycles.mp (Subalgebra.list_prod_mem _ ?_)
  intro v hv; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv; rw [IsDGAlgebra.mem_cycles]
  simpa only [torusDlogOne_apply, DeRham.coe_dlogForm] using
    TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D (R := R) (torusCharacterUnit R (m k))

variable (R N)

/-- The `R[M]`-linear map `R[M] ⊗[ℤ] ⋀[ℤ]^p M →ₗ[R[M]] Ω^p(R[M]/R)`. -/
noncomputable def torusLogMap (p : ℕ) :
    (AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[AddMonoidAlgebra R (N →+ ℤ)]
      DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p := AlgebraTensorModule.lift
    { toFun := fun a ↦ (LinearMap.lsmul (AddMonoidAlgebra R (N →+ ℤ)) _ a).restrictScalars ℤ ∘ₗ
        torusDlog R N p
      map_add' := fun _ _ ↦ by ext ω; simp, map_smul' := fun _ _ ↦ by ext ω; simp [mul_smul] }

/-- The constant-coefficient map `R ⊗[ℤ] ⋀[ℤ]^p M →ₗ[R] Ω^p(R[M]/R)`. -/
noncomputable def toricGlobalLogMap (p : ℕ) :
    (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[R] DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  AlgebraTensorModule.lift
    { toFun := fun r ↦ (LinearMap.lsmul R _ r).restrictScalars ℤ ∘ₗ torusDlog R N p
      map_add' := fun _ _ ↦ by ext ω; simp, map_smul' := fun _ _ ↦ by ext ω; simp [mul_smul] }

variable {R N}
@[simp] theorem torusLogMap_tmul (p : ℕ) (a : AddMonoidAlgebra R (N →+ ℤ)) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusLogMap R N p (a ⊗ₜ ω) = a • torusDlog R N p ω := (rfl)
@[simp] theorem toricGlobalLogMap_tmul (p : ℕ) (r : R) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    toricGlobalLogMap R N p (r ⊗ₜ ω) = r • torusDlog R N p ω := (rfl)

end TorusDlog

section ChartDefinition

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i)

/-- The canonical `R`-algebra inclusion `R[P_σ] →ₐ[R] R[M]` of a toric chart ring into the
coordinate ring of the dense torus. -/
noncomputable def chartToTorus (σ : PointedCone ℝ V) :
    affineChartRing R hi σ →ₐ[R] AddMonoidAlgebra R (N →+ ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (dualSemigroup hi σ).subtype

variable {R hi}
@[simp] theorem chartToTorus_single (σ : PointedCone ℝ V) (m : dualSemigroup hi σ) (r : R) :
    chartToTorus R hi σ (single m r) = single (m : N →+ ℤ) r := by simp [chartToTorus]
theorem chartToTorus_injective (σ : PointedCone ℝ V) : Function.Injective (chartToTorus R hi σ) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
@[simp] theorem chartToTorus_comp_faceAffineChartRingMap {σ τ : PointedCone ℝ V}
    (hτσ : τ.IsFaceOf σ) :
    (chartToTorus R hi τ).comp (faceAffineChartRingMap R hi hτσ) = chartToTorus R hi σ :=
  AlgHom.ext (mapDomain_faceAffineChartRingMap R hi hτσ)

variable (R hi)

/-- Basis-free logarithmic `p`-forms on the affine toric chart of a cone `σ`. -/
noncomputable def toricLogForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (p : ℕ) :
    Submodule R (DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) where
  carrier := {η | ∀ f ∈ ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ,
    chartToTorus R hi σ f • η ∈ Set.range (DeRham.pullback (chartToTorus R hi σ) p) ∧
    chartToTorus R hi σ f • DeRham.d R _ p η ∈
      Set.range (DeRham.pullback (chartToTorus R hi σ) (p + 1))}
  zero_mem' _ _ := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' hη hξ f hf :=
    let ⟨ω₁, hω₁⟩ := (hη f hf).1; let ⟨ω₂, hω₂⟩ := (hξ f hf).1
    let ⟨θ₁, hθ₁⟩ := (hη f hf).2; let ⟨θ₂, hθ₂⟩ := (hξ f hf).2
    ⟨⟨ω₁ + ω₂, by rw [map_add, hω₁, hω₂, smul_add]⟩,
      ⟨θ₁ + θ₂, by rw [map_add, hθ₁, hθ₂, map_add, smul_add]⟩⟩
  smul_mem' r _ hη f hf :=
    let ⟨ω, hω⟩ := (hη f hf).1; let ⟨θ, hθ⟩ := (hη f hf).2
    ⟨⟨r • ω, by rw [DeRham.pullback_base_smul, hω, smul_comm]⟩,
      ⟨r • θ, by rw [DeRham.pullback_base_smul, hθ, LinearMap.map_smul, smul_comm]⟩⟩

variable {R hi}

theorem mem_toricLogForms_iff {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    η ∈ toricLogForms R hi hσ p ↔
      ∀ f ∈ ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ,
        chartToTorus R hi σ f • η ∈ Set.range (DeRham.pullback (chartToTorus R hi σ) p) ∧
        chartToTorus R hi σ f • DeRham.d R _ p η ∈
          Set.range (DeRham.pullback (chartToTorus R hi σ) (p + 1)) := Iff.rfl

/-- `toricLogForms` is closed under the de Rham differential. -/
theorem d_mem_toricLogForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {p : ℕ}
    {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p} (hη : η ∈ toricLogForms R hi hσ p) :
    DeRham.d R _ p η ∈ toricLogForms R hi hσ (p + 1) := fun f hf ↦ ⟨(hη f hf).2, ⟨0, by simp⟩⟩

/-- When the boundary ideal of `σ` is principal generated by `f`, `toricLogForms` coincides with
`TauCeti.DeRham.logForms` along `f`. -/
theorem mem_toricLogForms_iff_mem_logForms {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    {f : affineChartRing R hi σ}
    (hf : Ideal.span {f} = ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ R ρ) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    letI := (chartToTorus R hi σ).toRingHom.toAlgebra
    haveI : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
      IsScalarTower.of_algHom (chartToTorus R hi σ)
    η ∈ toricLogForms R hi hσ p ↔
      η ∈ DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) f p := by
  let _ := (chartToTorus R hi σ).toRingHom.toAlgebra
  have _ : IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
    IsScalarTower.of_algHom (chartToTorus R hi σ)
  have hpull : IsScalarTower.toAlgHom R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ := AlgHom.ext fun _ ↦ rfl
  have hsmul (q : ℕ) (a : affineChartRing R hi σ)
      (ζ : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) q) : a • ζ = chartToTorus R hi σ a • ζ :=
    (IsScalarTower.algebraMap_smul (AddMonoidAlgebra R (N →+ ℤ)) a ζ).symm
  refine ⟨fun h ↦ by
    have hm := h f (hf ▸ Ideal.mem_span_singleton_self f)
    rwa [DeRham.mem_logForms_iff, hpull, hsmul, hsmul], fun h g hg ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hf ▸ hg)
  rw [DeRham.mem_logForms_iff, hpull] at h; obtain ⟨⟨ω, hω⟩, ⟨θ, hθ⟩⟩ := h
  have step (q : ℕ) (ζ : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) q)
      (η' : DeRham.Forms R (affineChartRing R hi σ) q)
      (hη' : DeRham.pullback (chartToTorus R hi σ) q η' = f • ζ) :
      chartToTorus R hi σ (a * f) • ζ ∈ Set.range (DeRham.pullback (chartToTorus R hi σ) q) :=
    ⟨a • η', by
      rw [← hpull, DeRham.pullback_toAlgHom_smul, hpull, hη', map_mul, mul_smul, hsmul, hsmul]⟩
  exact ⟨step p η ω hω, step (p + 1) (DeRham.d R _ p η) θ hθ⟩

end ChartDefinition

section RegularChart

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}

private noncomputable def dualBasisInt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) : Module.Basis ι ℤ (N →+ ℤ) :=
  b.dualBasis.map (addMonoidHomLequivInt ℤ).symm

@[simp]
private theorem dualBasisInt_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) (k : ι) :
    dualBasisInt b k = (b.coord k).toAddMonoidHom := by
  ext m; change (b.dualBasis k) m = (b.coord k) m
  rw [Module.Basis.dualBasis_apply, Module.Basis.coord_apply]

private theorem regularChartRingEquiv_symm_coord (hσ : IsToricCone i σ) {l : ℕ}
    {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (c : ToricRay σ ⊕ Fin l) :
    (regularChartRingEquiv R hi hσ hb).symm (single (Sum.elim (fun ρ ↦ (Finsupp.single ρ 1, 0))
      (fun j ↦ (0, Finsupp.single j 1)) c) 1) = single (dualSemigroupCoord hi hσ hb c) 1 := by
  rw [regularChartRingEquiv_symm_single]; congr 1; apply Subtype.ext
  refine AddMonoidHom.toIntLinearMap_injective (b.ext fun k ↦ ?_)
  cases c <;> cases k <;> simp [Module.Basis.coord_apply]

private theorem regularChart_boundary_span_eq (hσ : IsRegularCone i σ) {r l : ℕ}
    {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    Ideal.span ({(regularChartCoord R hi hσ.toIsToricCone hb e
      (∏ j : Fin r, MvPolynomial.X (Fin.castLE (Nat.le_add_right r l) j)))} : Set _) =
      ⨅ ρ : ToricRay σ, rayChartIdeal hi hσ.toIsToricCone R ρ := by
  let _ : Fintype (ToricRay σ) := Fintype.ofEquiv (Fin r) e
  rw [hσ.iInf_rayChartIdeal_eq_prod R hi, regularChartCoord_prod_X_castLE]
  have hm := map_regularChartRingEquiv_prod_rayChartIdeal R hi hσ.toIsToricCone hb
  rw [RingEquiv.toRingHom_eq_coe] at hm; symm
  rw [← (∏ ρ : ToricRay σ, rayChartIdeal hi hσ.toIsToricCone R ρ).map_of_equiv
    (regularChartRingEquiv R hi hσ.toIsToricCone hb).toRingEquiv,
    hm, Ideal.map_span, Set.image_singleton]; simp

private theorem isLocalization_away_boundary_regular (hσ : IsRegularCone i σ) {r l : ℕ}
    {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    let f := regularChartCoord R hi hσ.toIsToricCone hb e
      (∏ j : Fin r, MvPolynomial.X (Fin.castLE (Nat.le_add_right r l) j))
    letI := (chartToTorus R hi σ).toRingHom.toAlgebra
    IsLocalization.Away f (AddMonoidAlgebra R (N →+ ℤ)) := by classical
  let _ : Fintype (ToricRay σ) := Fintype.ofEquiv (Fin r) e
  let _ := (chartToTorus R hi σ).toRingHom.toAlgebra
  let m₀ := ∑ ρ : ToricRay σ, dualSemigroupCoord hi hσ.toIsToricCone hb (Sum.inl ρ)
  have hm₀ (k) : (m₀ : N →+ ℤ) (b k) = match k with | Sum.inl _ => 1 | Sum.inr _ => 0 := by
    have hs : ∀ (u : Finset (ToricRay σ)) (g : ToricRay σ → dualSemigroup hi σ),
        ((∑ ρ ∈ u, g ρ : dualSemigroup hi σ) : N →+ ℤ) (b k) =
          ∑ ρ ∈ u, ((g ρ : dualSemigroup hi σ) : N →+ ℤ) (b k) := fun u g ↦ by
      induction u using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ ih =>
        rw [Finset.sum_cons, AddSubmonoid.coe_add, AddMonoidHom.add_apply, ih, Finset.sum_cons]
    rw [hs]; cases k with
    | inl ρ =>
      simp [coe_dualSemigroupCoord, Module.Basis.coord_apply, Finsupp.single_apply]
    | inr _ => simp [coe_dualSemigroupCoord, Module.Basis.coord_apply]
  have hf : regularChartCoord R hi hσ.toIsToricCone hb e
      (∏ j : Fin r, MvPolynomial.X (Fin.castLE (Nat.le_add_right r l) j)) = single m₀ 1 := by
    rw [regularChartCoord_prod_X_castLE, boundaryMonomial_eq_single,
      regularChartRingEquiv_symm_single]
    congr 1; apply Subtype.ext; refine AddMonoidHom.toIntLinearMap_injective (b.ext fun k ↦ ?_)
    cases k with
    | inl ρ => simpa [regularDualSemigroupEquiv_symm_apply_inl] using (hm₀ (Sum.inl ρ)).symm
    | inr j => simpa [regularDualSemigroupEquiv_symm_apply_inr] using (hm₀ (Sum.inr j)).symm
  rw [hf]; refine AddMonoidAlgebra.isLocalization_away_mapDomainRingHom R
    (dualSemigroup hi σ).subtype Subtype.val_injective m₀ ⟨toAddUnits _, rfl⟩ fun m ↦ ?_
  let k : ℕ := Finset.univ.sup fun ρ : ToricRay σ ↦ (-(m (b (Sum.inl ρ)))).toNat
  refine ⟨k, ⟨m + k • (m₀ : N →+ ℤ), (mem_dualSemigroup_iff_of_isPrimitiveGenerator hi
    hσ.toIsToricCone hb _).2 fun ρ ↦ ?_⟩, rfl⟩
  have := Finset.le_sup (f := fun ρ : ToricRay σ ↦ (-(m (b (Sum.inl ρ)))).toNat) (Finset.mem_univ ρ)
  rw [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hm₀ (Sum.inl ρ), nsmul_eq_mul, mul_one]
  omega

private theorem boundaryCoordinate_cancel_prod {ι Q : Type*} [AddCommGroup Q]
    {k : ι} {t : Finset ι} (hk : k ∉ t) {y : AddMonoidAlgebra R ((ι →₀ ℕ) × Q)}
    (hdvd : boundaryCoordinate R Q k ∣ (∏ j ∈ t, boundaryCoordinate R Q j) * y) :
    boundaryCoordinate R Q k ∣ y := by classical
  rw [← Ideal.mem_span_singleton, mem_span_boundaryCoordinate_iff] at hdvd ⊢; intro p hp
  have hprod : ∀ u : Finset ι,
      ∏ j ∈ u, boundaryCoordinate R Q j = single (∑ j ∈ u, Finsupp.single j 1, (0 : Q)) 1 := by
    intro u; induction u using Finset.cons_induction with
    | empty => simp [one_def]; rfl
    | cons a u _ ih =>
      rw [Finset.prod_cons, ih, boundaryCoordinate_def, single_mul_single, mul_one, Finset.sum_cons]
      exact congrArg (fun x ↦ single x 1) (Prod.ext rfl (add_zero _))
  have hsz : ∀ u : Finset ι, k ∉ u → (∑ j ∈ u, Finsupp.single j 1 : ι →₀ ℕ) k = 0 := by
    intro u; induction u using Finset.cons_induction with
    | empty => simp
    | cons a u _ ih =>
      intro hu; rw [Finset.sum_cons, add_apply,
        Finsupp.single_eq_of_ne (fun h : k = a ↦ hu (h ▸ Finset.mem_cons_self a u)), zero_add]
      exact ih fun h ↦ hu (Finset.mem_cons_of_mem h)
  have h := hdvd ((∑ j ∈ t, Finsupp.single j 1, 0) + p) <| by
    change (∑ j ∈ t, Finsupp.single j 1 : ι →₀ ℕ) k + p.1 k = 0; rw [hsz t hk, hp, add_zero]
  rwa [hprod t, AddMonoidAlgebra.coeff_single_mul_add, one_mul] at h

private abbrev boundaryIndexSet (r l : ℕ) : Finset (Fin (r + l)) :=
  Finset.univ.map ⟨Fin.castLE (Nat.le_add_right r l), Fin.castLE_injective _⟩

private theorem regularChartCoord_cancel_prod (hσ : IsToricCone i σ) {r l : ℕ}
    {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ)
    {k : Fin (r + l)} (hk : k ∈ boundaryIndexSet r l)
    {t : Finset (Fin (r + l))} (ht : t ⊆ boundaryIndexSet r l) (hkt : k ∉ t)
    {y : affineChartRing R hi σ}
    (hdvd : regularChartCoord R hi hσ hb e (MvPolynomial.X k) ∣
      (∏ j ∈ t, regularChartCoord R hi hσ hb e (MvPolynomial.X j)) * y) :
    regularChartCoord R hi hσ hb e (MvPolynomial.X k) ∣ y := by
  classical
  let _ : Fintype (ToricRay σ) := Fintype.ofEquiv (Fin r) e
  let eqv := (regularChartRingEquiv R hi hσ hb).toRingEquiv
  obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp hk
  let t' : Finset (ToricRay σ) :=
    Finset.univ.filter fun ρ ↦ Fin.castLE (Nat.le_add_right r l) (e.symm ρ) ∈ t
  have hpm : eqv (∏ j ∈ t, regularChartCoord R hi hσ hb e (MvPolynomial.X j)) =
      ∏ ρ ∈ t', boundaryCoordinate R (Fin l →₀ ℤ) ρ := by
    rw [map_prod]
    refine Finset.prod_bij (fun j hj ↦ e ⟨j.val, by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp (ht hj); exact j₁.isLt⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hj; simp⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (fun x : Fin r ↦ x.val) (e.injective heq)))
      (fun ρ hρ ↦ ⟨Fin.castLE (Nat.le_add_right r l) (e.symm ρ),
        (Finset.mem_filter.mp hρ).2, by simp⟩)
      (fun j hj ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp (ht hj); simp [eqv, regularChartCoord_X_castLE])
  have hy' := boundaryCoordinate_cancel_prod R
    (fun hm ↦ hkt (by simpa [t'] using (Finset.mem_filter.mp hm).2) : e j₀ ∉ t') <| by
    rw [← hpm, ← map_mul]; simpa [eqv, regularChartCoord_X_castLE] using map_dvd eqv.toRingHom hdvd
  simpa [eqv, regularChartCoord_X_castLE] using map_dvd eqv.symm.toRingHom hy'

private noncomputable def regularChartUnit (hσ : IsToricCone i σ) {l : ℕ}
    {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (j : Fin l) :
    (affineChartRing R hi σ)ˣ :=
  let m := dualSemigroupCoord hi hσ hb (Sum.inr j)
  have hn : -(m : N →+ ℤ) ∈ dualSemigroup hi σ :=
    (mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hσ hb _).2 fun _ ↦ by simp [m]
  AddMonoidAlgebra.unitsSingle (1, Multiplicative.ofAdd
    ⟨m, ⟨-(m : N →+ ℤ), hn⟩, Subtype.ext (add_neg_cancel _), Subtype.ext (neg_add_cancel _)⟩)

end RegularChart

section RegularChartHelper

variable {R : Type*} [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
  (hσ : IsRegularCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
  (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (eRay : Fin r ≃ ToricRay σ)
  [Algebra (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))]
  [IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))]
  (s : Finset (Fin (r + l)))
  (bΩ : Module.Basis (Fin (r + l)) (affineChartRing R hi σ)
    (KaehlerDifferential R (affineChartRing R hi σ)))
  (hs_D : ∀ k, KaehlerDifferential.D R (affineChartRing R hi σ)
    (regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k)) = bΩ k)
  [hloc : IsLocalization.Away
    (∏ j ∈ s, regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X j))
    (AddMonoidAlgebra R (N →+ ℤ))]
  (hreg_x : ∀ k ∈ s,
    regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k) ∈
      nonZeroDivisors (affineChartRing R hi σ))
  (hcancel_x : ∀ k ∈ s, ∀ t ⊆ s, k ∉ t → ∀ y,
    regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k) ∣
      (∏ j ∈ t, regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X j)) * y →
    regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k) ∣ y)

private theorem dualBasisInt_reindex_coord {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℤ N) (e : ι ≃ κ) (k : κ) :
    dualBasisInt (b.reindex e) k = (b.coord (e.symm k)).toAddMonoidHom := by classical
  ext m; simp only [dualBasisInt_apply]
  change (b.reindex e).coord k m = b.coord (e.symm k) m
  rw [Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]

include hloc in
private theorem regularChart_dlogOne_inl (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (j : Fin r) :
    let k := Fin.castLE (Nat.le_add_right r l) j
    torusDlogOne R N (dualBasisInt (b.reindex
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm) k) =
      (DeRham.logFormsBasisOne (AddMonoidAlgebra R (N →+ ℤ)) bΩ
        (fun t ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X t))
        s hs_D hreg_x hcancel_x k : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) := by
  intro k; have hks : k ∈ s := hs ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hcast : finSumFinEquiv.symm k = Sum.inl j := by
    simpa [k, Fin.castAdd] using finSumFinEquiv_symm_apply_castAdd (m := r) (n := l) j
  rw [DeRham.coe_logFormsBasisOne_of_mem _ _ _ _ _ _ hks, torusDlogOne_apply,
    dualBasisInt_reindex_coord, show (finSumFinEquiv.symm.trans _).symm.symm k =
      Sum.inl (eRay j) by simp [hcast]]
  congr 1; apply Units.ext
  rw [coe_torusCharacterUnit, IsUnit.unit_spec, halgT, regularChartCoord_X_castLE,
    boundaryCoordinate_def, ← coe_dualSemigroupCoord hi hσ.toIsToricCone hb (Sum.inl (eRay j))]
  exact ((congrArg (chartToTorus R hi σ) (regularChartRingEquiv_symm_coord R hi
    hσ.toIsToricCone hb (Sum.inl (eRay j)))).trans (chartToTorus_single _ _ 1)).symm

include hloc in
private theorem regularChart_dlogOne_inr (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (j : Fin l) :
    let k := Fin.natAdd r j
    torusDlogOne R N (dualBasisInt (b.reindex
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm) k) =
      (((regularChartUnit R hi hσ.toIsToricCone hb j)⁻¹ : (affineChartRing R hi σ)ˣ) :
        affineChartRing R hi σ) • (DeRham.logFormsBasisOne (AddMonoidAlgebra R (N →+ ℤ)) bΩ
          (fun t ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X t))
          s hs_D hreg_x hcancel_x k : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) := by
  intro k; have hnot : k ∉ s := fun hm ↦ by
    obtain ⟨_, _, hj₀⟩ := Finset.mem_map.mp (hs ▸ hm); have := congrArg Fin.val hj₀
    dsimp [k] at this; omega
  rw [DeRham.coe_logFormsBasisOne_of_notMem _ _ _ _ _ _ hnot, torusDlogOne_apply,
    dualBasisInt_reindex_coord, show (finSumFinEquiv.symm.trans _).symm.symm k =
      Sum.inr j by simp [k, finSumFinEquiv_symm_apply_natAdd]]
  let m : N →+ ℤ := (dualSemigroupCoord hi hσ.toIsToricCone hb (Sum.inr j) : dualSemigroup hi σ)
  have hxk : regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k) =
      (regularChartUnit R hi hσ.toIsToricCone hb j : _) := by
    rw [show k = Fin.natAdd r j from rfl, regularChartCoord_X_natAdd]
    exact (regularChartRingEquiv_symm_coord R hi hσ.toIsToricCone hb (Sum.inr j)).trans
      (by simp [regularChartUnit])
  have hu : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
      (regularChartUnit R hi hσ.toIsToricCone hb j : _) = (torusCharacterUnit R m : _) := by
    rw [halgT]; simp [regularChartUnit, m]
  have hpull : DeRham.pullback (IsScalarTower.toAlgHom R (affineChartRing R hi σ)
        (AddMonoidAlgebra R (N →+ ℤ))) 1 (exteriorPower.ιMulti _ 1 fun _ ↦ bΩ k) =
      (regularChartUnit R hi hσ.toIsToricCone hb j : affineChartRing R hi σ) •
        DeRham.dlogForm R (AddMonoidAlgebra R (N →+ ℤ)) (torusCharacterUnit R m) := by
    rw [← IsScalarTower.algebraMap_smul (AddMonoidAlgebra R (N →+ ℤ))
        (regularChartUnit R hi hσ.toIsToricCone hb j : affineChartRing R hi σ),
      hu, DeRham.unit_smul_dlogForm, DeRham.pullback_ιMulti]
    congr 1; funext i₀; rw [Fin.eq_zero i₀, Function.comp_apply, ← hs_D k, hxk,
      KaehlerDifferential.mapSemilinear_D]
    change KaehlerDifferential.D R _ (algebraMap _ _ _) = _; rw [hu]; rfl
  rw [hpull, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  dsimp only [m]; rw [coe_dualSemigroupCoord hi hσ.toIsToricCone hb (Sum.inr j)]

include bΩ hs_D hloc hreg_x hcancel_x in
private theorem regularChart_logFormsOneEquiv (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) :
    ∃ (e1 : (affineChartRing R hi σ ⊗[ℤ] (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
        DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
          (∏ j ∈ s, regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X j)) 1),
      ∀ m : N →+ ℤ, (e1 (1 ⊗ₜ m) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) 1) =
        torusDlogOne R N m := by
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k)
  let bM := dualBasisInt (b.reindex
    (finSumFinEquiv.symm.trans (Equiv.sumCongr eRay (Equiv.refl (Fin l)))).symm)
  let bLog1 := DeRham.logFormsBasisOne T bΩ x s hs_D hreg_x hcancel_x
  let uLog : Fin (r + l) → Aˣ := fun k ↦
    if h : k.val < r then 1 else regularChartUnit R hi hσ.toIsToricCone hb ⟨k.val - r, by omega⟩
  have hu (k : Fin (r + l)) : torusDlogOne R N (bM k) =
      (((uLog k)⁻¹ : Aˣ) : A) • (bLog1 k : DeRham.Forms R T 1) := by
    by_cases hk : k.val < r
    · simp only [uLog, hk, ↓reduceDIte, inv_one, Units.val_one, one_smul]
      exact regularChart_dlogOne_inl hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT ⟨k.val, hk⟩
    · simp only [uLog, hk, ↓reduceDIte]
      have hke : k = Fin.natAdd r ⟨k.val - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have h := regularChart_dlogOne_inr hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT
        ⟨k.val - r, by omega⟩
      rwa [← hke] at h
  have hm1 : ∀ m, torusDlogOne R N m ∈ DeRham.logForms R A T (∏ j ∈ s, x j) 1 := fun m ↦ by
    rw [← bM.sum_repr m, map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_zsmul, hu k]; exact zsmul_mem (Submodule.smul_mem _ _ (bLog1 k).property) _
  let ψ1 : (N →+ ℤ) →ₗ[ℤ] DeRham.logForms R A T (∏ j ∈ s, x j) 1 := AddMonoidHom.toIntLinearMap
    { toFun := fun m ↦ ⟨torusDlogOne R N m, hm1 m⟩, map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let φ1 := AlgebraTensorModule.lift
    ({ toFun := fun a ↦ (LinearMap.lsmul A _ a).restrictScalars ℤ ∘ₗ ψ1
       map_add' := fun _ _ ↦ by ext m; simp, map_smul' := fun _ _ ↦ by ext m; simp [mul_smul] } :
      A →ₗ[A] (N →+ ℤ) →ₗ[ℤ] DeRham.logForms R A T (∏ j ∈ s, x j) 1)
  let e1 := (bM.baseChange A).equiv (bLog1.unitsSMul fun k ↦ (uLog k)⁻¹) (Equiv.refl _)
  have he1 : e1.toLinearMap = φ1 := (bM.baseChange A).ext fun k ↦ Subtype.ext <| by
    change ((e1 ((bM.baseChange A) k)) : DeRham.Forms R T 1) = (φ1 ((bM.baseChange A) k) : _)
    rw [show e1 ((bM.baseChange A) k) = (bLog1.unitsSMul fun j ↦ (uLog j)⁻¹) k from
      Module.Basis.equiv_apply _ _ _ _, Module.Basis.unitsSMul_apply,
      Units.smul_def, Submodule.coe_smul_of_tower, ← hu k]; simp [φ1, ψ1]
  exact ⟨e1, fun m ↦ (congrArg Subtype.val (LinearMap.congr_fun he1 (1 ⊗ₜ m))).trans
    (by simp [φ1, ψ1])⟩

include bΩ hs_D hloc hreg_x hcancel_x in
private theorem regularChart_logFormsEquiv_of_basis (hs : s = boundaryIndexSet r l)
    (halgT : algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ) (p : ℕ) :
    ∃ (e : (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[affineChartRing R hi σ]
        DeRham.logForms R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ))
          (∏ j ∈ s, regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X j)) p),
      ∀ (a : affineChartRing R hi σ) (ω : ⋀[ℤ]^p (N →+ ℤ)),
        (e (a ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
          chartToTorus R hi σ a • torusDlog R N p ω := by
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k)
  obtain ⟨e1, he1⟩ := regularChart_logFormsOneEquiv hσ hb eRay s bΩ hs_D hreg_x hcancel_x hs halgT
  let eMap : (⋀[A]^p (A ⊗[ℤ] (N →+ ℤ))) ≃ₗ[A] ⋀[A]^p (DeRham.logForms R A T (∏ j ∈ s, x j) 1) :=
    { toLinearMap := exteriorPower.map p e1.toLinearMap
      invFun := exteriorPower.map p e1.symm.toLinearMap
      left_inv := fun _ ↦ by simp [← LinearMap.comp_apply, ← exteriorPower.map_comp]
      right_inv := fun _ ↦ by simp [← LinearMap.comp_apply, ← exteriorPower.map_comp] }
  let eAll := (exteriorPower.baseChangeEquiv ℤ (N →+ ℤ) A p).trans
    (eMap.trans (DeRham.exteriorPowerLogFormsEquiv T bΩ x s hs_D hreg_x hcancel_x p))
  have hgen : ∀ (a : A) (v : Fin p → N →+ ℤ),
      (eAll (a ⊗ₜ exteriorPower.ιMulti ℤ p v) : DeRham.Forms R T p) =
        chartToTorus R hi σ a • torusDlog R N p (exteriorPower.ιMulti ℤ p v) := fun a v ↦ by
    apply Subtype.ext
    rw [show (eAll (a ⊗ₜ _) : DeRham.Forms R T p) = (DeRham.exteriorPowerLogFormsEquiv T bΩ x s
        hs_D hreg_x hcancel_x p (eMap (exteriorPower.baseChangeEquiv ℤ (N →+ ℤ) A p
          (a ⊗ₜ exteriorPower.ιMulti ℤ p v))) : DeRham.Forms R T p) from rfl,
      exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, map_smul,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      show eMap (exteriorPower.ιMulti A p _) = exteriorPower.map p e1.toLinearMap _ from rfl,
      exteriorPower.map_apply_ιMulti, DeRham.coe_exteriorPowerLogFormsEquiv_ιMulti,
      Submodule.coe_smul_of_tower, coe_torusDlog_ιMulti, ← IsScalarTower.algebraMap_smul T a, halgT]
    exact congrArg (chartToTorus R hi σ a • ·) <| congrArg List.prod <|
      List.ext_getElem (by simp) fun k _ _ ↦ by simp [he1]
  refine ⟨eAll, fun a ω ↦ Submodule.span_induction (fun _ ⟨v, hv⟩ ↦ hv ▸ hgen a v)
    (by rw [tmul_zero, eAll.map_zero, ZeroMemClass.coe_zero, map_zero, smul_zero])
    (fun _ _ _ _ h₁ h₂ ↦ by
      rw [tmul_add, eAll.map_add, Submodule.coe_add, h₁, h₂, map_add, smul_add])
    (fun z _ _ h ↦ by rw [show (a ⊗ₜ[ℤ] (z • _) : A ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) = z • (a ⊗ₜ _) from
        (TensorProduct.tmul_smul _ _ _).trans (TensorProduct.smul_tmul' _ _ _).symm,
        show eAll (z • _) = z • eAll _ from map_zsmul eAll.toLinearMap z _,
        Submodule.coe_smul_of_tower, h, map_zsmul, smul_comm])
    (exteriorPower.mem_span_ιMulti ω)⟩

end RegularChartHelper

section RegularChart

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}

private theorem regularChart_logEquiv_exists (hσ : IsRegularCone i σ) (p : ℕ) :
    ∃ (e : (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[R]
        toricLogForms R hi hσ.toIsToricCone p),
      ∀ (a : affineChartRing R hi σ) (ω : ⋀[ℤ]^p (N →+ ℤ)),
        (e (a ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
          chartToTorus R hi σ a • torusDlog R N p ω := by classical
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite _
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  let r := Fintype.card (ToricRay σ); let eRay := (Fintype.equivFin (ToricRay σ)).symm
  let A := affineChartRing R hi σ; let T := AddMonoidAlgebra R (N →+ ℤ)
  let x := fun k ↦ regularChartCoord R hi hσ.toIsToricCone hb eRay (MvPolynomial.X k)
  let s := boundaryIndexSet r l
  let _ := (chartToTorus R hi σ).toRingHom.toAlgebra
  have _ : IsScalarTower R A T := IsScalarTower.of_algHom (chartToTorus R hi σ)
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
    rw [hp]; exact regularChart_boundary_span_eq R hi hσ hb eRay
  have _ : IsLocalization.Away (∏ k ∈ s, x k) T := by
    rw [hp]; exact isLocalization_away_boundary_regular R hi hσ hb eRay
  have hr : ∀ k ∈ s, x k ∈ nonZeroDivisors A := fun _ hk ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    change regularChartCoord R hi hσ.toIsToricCone hb eRay
      (MvPolynomial.X (Fin.castLE (Nat.le_add_right r l) j)) ∈ _
    rw [regularChartCoord_X_castLE, ← MulEquivClass.map_nonZeroDivisors
      (regularChartRingEquiv R hi hσ.toIsToricCone hb).symm.toRingEquiv]
    exact ⟨_, boundaryCoordinate_def (R := R) (Q := Fin l →₀ ℤ) (eRay j) ▸
      TauCeti.AddMonoidAlgebra.single_mem_nonZeroDivisors_iff.mpr (one_mem _), rfl⟩
  have hc : ∀ k ∈ s, ∀ t ⊆ s, k ∉ t → ∀ y, x k ∣ (∏ j ∈ t, x j) * y → x k ∣ y :=
    fun _ hk _ ht hkt _ h ↦ regularChartCoord_cancel_prod R hi hσ.toIsToricCone hb eRay hk ht hkt h
  obtain ⟨eAll, heAll⟩ := regularChart_logFormsEquiv_of_basis hσ hb eRay s bΩ hs_D hr hc rfl rfl p
  have hm := mem_toricLogForms_iff_mem_logForms hσ.toIsToricCone hf p
  exact ⟨(eAll.restrictScalars R).trans
    { toFun := fun z ↦ ⟨z.val, (hm z.val).2 z.property⟩
      invFun := fun z ↦ ⟨z.val, (hm z.val).1 z.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, heAll⟩

/-- Every torus-invariant logarithmic form lies in `toricLogForms` on every regular cone. -/
theorem torusDlog_mem_toricLogForms (hσ : IsRegularCone i σ) (p : ℕ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusDlog R N p ω ∈ toricLogForms R hi hσ.toIsToricCone p := by
  obtain ⟨e, he⟩ := regularChart_logEquiv_exists R hi hσ p
  have h := he 1 ω; rw [map_one, one_smul] at h; exact h ▸ (e (1 ⊗ₜ ω)).property

private noncomputable def chartToTorusRTensor {σ : PointedCone ℝ V} (p : ℕ) :
    (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[R]
      (AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) :=
  AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ)) (chartToTorus R hi σ).toLinearMap

@[simp] private theorem chartToTorusRTensor_tmul {σ : PointedCone ℝ V} (p : ℕ)
    (a : affineChartRing R hi σ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    chartToTorusRTensor R hi p (a ⊗ₜ ω) = chartToTorus R hi σ a ⊗ₜ ω := (rfl)

/-- **Basis-free chart isomorphism for regular toric cones**:
`R[P_σ] ⊗[ℤ] ⋀[ℤ]^p M ≃ₗ[R] toricLogForms R hi hσ.toIsToricCone p`. -/
noncomputable def toricChartLogEquiv (hσ : IsRegularCone i σ) (p : ℕ) :
    (affineChartRing R hi σ ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[R]
      toricLogForms R hi hσ.toIsToricCone p :=
  let g := (torusLogMap R N p).restrictScalars R ∘ₗ chartToTorusRTensor R hi (σ := σ) p
  have hm : ∀ z, g z ∈ toricLogForms R hi hσ.toIsToricCone p := fun z ↦ by
    obtain ⟨e, he⟩ := regularChart_logEquiv_exists R hi hσ p
    induction z using TensorProduct.inductionOn with
    | tmul a ω => simpa [g, he a ω] using (e (a ⊗ₜ ω)).property
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  LinearEquiv.ofBijective (g.codRestrict _ hm) (by
    obtain ⟨e, he⟩ := regularChart_logEquiv_exists R hi hσ p
    have heq : ∀ z, g z = (e z : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a ω => simp [g, he a ω]
      | add _ _ hx hy => rw [map_add, LinearEquiv.map_add, Submodule.coe_add, hx, hy]
    refine ⟨fun x y hxy ↦ e.injective (Subtype.ext ?_), fun y ↦ ?_⟩
    · have h := congrArg Subtype.val hxy; simp only [LinearMap.codRestrict_apply] at h
      rwa [heq x, heq y] at h
    · obtain ⟨x, hx⟩ := e.surjective y
      exact ⟨x, Subtype.ext ((heq x).trans (congrArg Subtype.val hx))⟩)

@[simp] theorem coe_toricChartLogEquiv_tmul (hσ : IsRegularCone i σ) (p : ℕ)
    (a : affineChartRing R hi σ) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    (toricChartLogEquiv R hi hσ p (a ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
      chartToTorus R hi σ a • torusDlog R N p ω := by simp [toricChartLogEquiv]

private theorem toricLogForms_bot_eq_top (p : ℕ) :
    toricLogForms R hi (isRegularCone_bot hi).toIsToricCone p = ⊤ := by
  let eBot := AddMonoidAlgebra.domCongr R R (denseTorusDualEquiv hi)
  have hcomp : (chartToTorus R hi ⊥).comp eBot.symm.toAlgHom = AlgHom.id R _ :=
    AlgHom.ext fun g ↦ by induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢; rw [map_add, map_add, hx, hy]
      | single m r => simp [eBot, denseTorusDualEquiv_symm_apply]
  refine le_antisymm le_top fun η _ f _ ↦
    ⟨⟨DeRham.pullback eBot.symm.toAlgHom p (chartToTorus R hi ⊥ f • η),
        by rw [← DeRham.pullback_comp_apply, hcomp, DeRham.pullback_id_apply]⟩,
      ⟨DeRham.pullback eBot.symm.toAlgHom (p + 1) (chartToTorus R hi ⊥ f • DeRham.d R _ p η),
        by rw [← DeRham.pullback_comp_apply, hcomp, DeRham.pullback_id_apply]⟩⟩

/-- **Differential forms on an algebraic torus**: for any finite free lattice `N` and any
commutative ring `R`, `R[M] ⊗[ℤ] ⋀[ℤ]^p M ≃ₗ[R[M]] Ω^p(R[M]/R)`. -/
noncomputable def torusFormsEquiv (N : Type*) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : ℕ) :
    (AddMonoidAlgebra R (N →+ ℤ) ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[AddMonoidAlgebra R (N →+ ℤ)]
      DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p :=
  let bFin : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N := (Module.Free.chooseBasis ℤ N).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm)
  let i₀ : N →+ (Fin (Module.finrank ℤ N) → ℝ) :=
    ((Int.castAddHom ℝ).compLeft _).comp bFin.equivFun.toAddMonoidHom
  let hi₀ : IsIntegralLattice i₀ := isIntegralLattice_of_basis bFin (Pi.basisFun ℝ _)
    fun k ↦ by ext j; by_cases h : k = j <;> simp [i₀, h]
  let eBot := AddMonoidAlgebra.domCongr R R (denseTorusDualEquiv hi₀)
  LinearEquiv.ofBijective (torusLogMap R N p) (by
    obtain ⟨e, he⟩ := regularChart_logEquiv_exists R hi₀ (isRegularCone_bot hi₀) p
    let eR := AlgebraTensorModule.congr eBot.symm.toLinearEquiv
      (LinearEquiv.refl ℤ (⋀[ℤ]^p (N →+ ℤ)))
    let eT := eR.trans ((e.restrictScalars R).trans
      (LinearEquiv.ofEq _ _ (toricLogForms_bot_eq_top R hi₀ p)))
    have hEq : ∀ z, torusLogMap R N p z = (eT z : DeRham.Forms R _ p) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a ω =>
        have hct : chartToTorus R hi₀ ⊥ (eBot.symm a) = a := by
          induction a using AddMonoidAlgebra.induction_linear with
          | zero => simp | add _ _ hx hy => rw [map_add, map_add, hx, hy]
          | single _ _ => simp [eBot, denseTorusDualEquiv_symm_apply]
        simp [eT, eR, he, hct]
      | add _ _ hx hy => rw [map_add, eT.map_add, Submodule.coe_add, hx, hy]
    exact (funext hEq : (torusLogMap R N p : _ → _) = _) ▸
      ((Equiv.subtypeUnivEquiv (fun _ ↦ trivial)).bijective.comp eT.bijective))

@[simp] theorem torusFormsEquiv_tmul {N : Type*} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : ℕ) (a : AddMonoidAlgebra R (N →+ ℤ)) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    torusFormsEquiv R N p (a ⊗ₜ ω) = a • torusDlog R N p ω := by simp [torusFormsEquiv]

end RegularChart

section GlobalSections

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- Global logarithmic `p`-forms on a fan `Φ`. -/
noncomputable def fanLogForms (Φ : Fan i) (p : ℕ) :
    Submodule R (DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :=
  ⨅ σ : Φ.cones, toricLogForms R Φ.lattice (Φ.isToricCone σ.property) p

variable {R}
@[simp] theorem mem_fanLogForms_iff (Φ : Fan i) (p : ℕ)
    (η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) :
    η ∈ fanLogForms R Φ p ↔
      ∀ σ (hσ : σ ∈ Φ.cones), η ∈ toricLogForms R Φ.lattice (Φ.isToricCone hσ) p := by
  simp [fanLogForms, Subtype.forall]
theorem d_mem_fanLogForms {Φ : Fan i} {p : ℕ}
    {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p} (hη : η ∈ fanLogForms R Φ p) :
    DeRham.d R _ p η ∈ fanLogForms R Φ (p + 1) :=
  (mem_fanLogForms_iff Φ (p + 1) _).2 fun σ hσ ↦
    d_mem_toricLogForms (Φ.isToricCone hσ) ((mem_fanLogForms_iff Φ p _).1 hη σ hσ)
theorem torusDlog_mem_fanLogForms {Φ : Fan i} (hreg : Φ.IsRegular) (p : ℕ)
    (ω : ⋀[ℤ]^p (N →+ ℤ)) : torusDlog R N p ω ∈ fanLogForms R Φ p :=
  (mem_fanLogForms_iff Φ p _).2 fun σ hσ ↦
    torusDlog_mem_toricLogForms R Φ.lattice (Fan.isRegular_iff.mp hreg σ hσ) p ω

private theorem coeff_eq_zero_of_forall_cone_mem_range {Φ : Fan i} (hcomp : Φ.IsComplete)
    {c : AddMonoidAlgebra R (N →+ ℤ)}
    (hc : ∀ σ (_ : σ ∈ Φ.cones), c ∈ Set.range (chartToTorus R Φ.lattice σ))
    {m : N →+ ℤ} (hm : m ≠ 0) : c.coeff m = 0 := by
  by_contra hne
  refine hm (hcomp.eq_zero_of_forall_ray_nonneg fun ρ ↦ ?_)
  obtain ⟨a, ha⟩ := hc ρ.toCone.val ρ.toCone.property
  have hmem : m ∈ dualSemigroup Φ.lattice ρ.toCone.val := by
    by_contra hnot; apply hne
    have hcoeff : ∀ a : affineChartRing R Φ.lattice ρ.toCone.val,
        (chartToTorus R Φ.lattice ρ.toCone.val a).coeff m = 0 := fun a ↦ by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, coeff_add]; change ((chartToTorus _ _ _ x).coeff m +
          (chartToTorus _ _ _ y).coeff m) = 0; rw [hx, hy, add_zero]
      | single y r =>
        rw [chartToTorus_single, coeff_single]
        by_cases h : (y : N →+ ℤ) = m
        · exact absurd (h ▸ y.property) hnot
        · simp [h]
    exact ha ▸ hcoeff a
  exact (Φ.mem_dualSemigroup_iff_forall_ray_le ρ.toCone m).1 hmem ρ le_rfl

private noncomputable def fanLogFormsMap (R : Type*) [CommRing R] {Φ : Fan i}
    (hreg : Φ.IsRegular) (p : ℕ) : (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) →ₗ[R] fanLogForms R Φ p :=
  (toricGlobalLogMap R N p).codRestrict (fanLogForms R Φ p) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r ω => exact Submodule.smul_mem _ r (torusDlog_mem_fanLogForms hreg p ω)
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

private theorem fanLogFormsMap_injective {Φ : Fan i} (hreg : Φ.IsRegular) (p : ℕ) :
    Function.Injective (fanLogFormsMap R hreg p) := by
  have _ : Module.Free ℤ N := Φ.lattice.free; have _ : Module.Finite ℤ N := Φ.lattice.finite
  let coeff0 : AddMonoidAlgebra R (N →+ ℤ) →ₗ[R] R :=
    { toFun := fun a ↦ a.coeff 0
      map_add' := fun a b ↦ by change (a + b).coeff 0 = a.coeff 0 + b.coeff 0; rw [coeff_add]; rfl
      map_smul' := fun r a ↦ by change (r • a).coeff 0 = r • a.coeff 0; rw [coeff_smul]; rfl }
  let r0 := AlgebraTensorModule.rTensor ℤ (⋀[ℤ]^p (N →+ ℤ)) coeff0
  have hcomp_id : (r0.comp ((torusFormsEquiv R N p).symm.toLinearMap.restrictScalars R)).comp
      ((fanLogForms R Φ p).subtype.comp (fanLogFormsMap R hreg p)) = LinearMap.id := by
    apply AlgebraTensorModule.ext; intro r ω
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, fanLogFormsMap, LinearMap.codRestrict_apply, toricGlobalLogMap_tmul,
      LinearEquiv.coe_toLinearMap]
    rw [show r • torusDlog R N p ω = torusFormsEquiv R N p ((algebraMap R _ r) ⊗ₜ ω) by
      simp [← IsScalarTower.algebraMap_smul (R := R) (A := AddMonoidAlgebra R (N →+ ℤ))],
      LinearEquiv.symm_apply_apply]
    change coeff0 (algebraMap R _ r) ⊗ₜ ω = r ⊗ₜ ω
    congr 1; simp [coeff0, Algebra.algebraMap_eq_smul_one, one_def]
  exact Function.LeftInverse.injective
    (g := r0 ∘ₗ (torusFormsEquiv R N p).symm.toLinearMap.restrictScalars R ∘ₗ
      (fanLogForms R Φ p).subtype)
    fun x ↦ by simpa using LinearMap.congr_fun hcomp_id x

private theorem fanLogFormsMap_surjective {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (p : ℕ) : Function.Surjective (fanLogFormsMap R hreg p) := by
  have _ : Module.Free ℤ N := Φ.lattice.free; have _ : Module.Finite ℤ N := Φ.lattice.finite
  intro ⟨η, hη⟩
  let b := (Module.Free.chooseBasis ℤ N).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm)
  let bP := (dualBasisInt b).exteriorPower p
  let _ : Fintype (Set.powersetCard (Fin (Module.finrank ℤ N)) p) := Fintype.ofFinite _
  let w := (torusFormsEquiv R N p).symm η
  let c I := (bP.baseChange (AddMonoidAlgebra R (N →+ ℤ))).repr w I
  have hc_range : ∀ σ (_ : σ ∈ Φ.cones) I, c I ∈ Set.range (chartToTorus R Φ.lattice σ) := by
    intro σ hσ I; let regσ := Fan.isRegular_iff.mp hreg σ hσ
    obtain ⟨zσ, hzσ⟩ := (toricChartLogEquiv R Φ.lattice regσ p).surjective
      ⟨η, (mem_fanLogForms_iff Φ p η).1 hη σ hσ⟩
    have hc : ∀ z, (toricChartLogEquiv R Φ.lattice regσ p z).val =
        torusFormsEquiv R N p (chartToTorusRTensor R Φ.lattice (σ := σ) p z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy =>
        rw [LinearEquiv.map_add, Submodule.coe_add, map_add, LinearEquiv.map_add, hx, hy]
    have hr : ∀ z, chartToTorus R Φ.lattice σ ((bP.baseChange _).repr z I) =
        (bP.baseChange _).repr (chartToTorusRTensor R Φ.lattice (σ := σ) p z) I := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy =>
        rw [LinearEquiv.map_add, add_apply, map_add, map_add, LinearEquiv.map_add, add_apply,
          hx, hy]
    have hEq : chartToTorusRTensor R Φ.lattice (σ := σ) p zσ = w :=
      (torusFormsEquiv R N p).injective ((hc zσ).symm.trans ((congrArg Subtype.val hzσ).trans
        ((torusFormsEquiv R N p).apply_symm_apply η).symm))
    exact ⟨_, (hr zσ).trans (by rw [hEq])⟩
  have hc_const (I) : c I = algebraMap R _ ((c I).coeff 0) := by
    ext m; by_cases hm : m = 0
    · subst hm; simp [Algebra.algebraMap_eq_smul_one, one_def]
    · rw [coeff_eq_zero_of_forall_cone_mem_range hcomp (fun σ hσ ↦ hc_range σ hσ I) hm]
      simp [Algebra.algebraMap_eq_smul_one, one_def, hm]
  refine ⟨∑ I, ((c I).coeff 0) ⊗ₜ bP I, Subtype.ext ?_⟩; rw [map_sum, Submodule.coe_sum]
  calc ∑ I, ((fanLogFormsMap R hreg p) (((c I).coeff 0) ⊗ₜ bP I)).val
      = ∑ I, c I • torusDlog R N p (bP I) := Finset.sum_congr rfl fun I _ ↦ by
          rw [show ((fanLogFormsMap R hreg p) (((c I).coeff 0) ⊗ₜ bP I)).val =
              ((c I).coeff 0) • torusDlog R N p (bP I) from rfl,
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
noncomputable def fanLogFormsEquiv {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (p : ℕ) : (R ⊗[ℤ] ⋀[ℤ]^p (N →+ ℤ)) ≃ₗ[R] fanLogForms R Φ p :=
  LinearEquiv.ofBijective (fanLogFormsMap R hreg p)
    ⟨fanLogFormsMap_injective hreg p, fanLogFormsMap_surjective hreg hcomp p⟩

@[simp] theorem coe_fanLogFormsEquiv_tmul {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (p : ℕ) (r : R) (ω : ⋀[ℤ]^p (N →+ ℤ)) :
    (fanLogFormsEquiv R hreg hcomp p (r ⊗ₜ ω) : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p) =
      r • torusDlog R N p ω := by simp [fanLogFormsEquiv, fanLogFormsMap]
variable {R}

/-- Every global logarithmic `p`-form on a complete regular toric variety is closed. -/
theorem d_eq_zero_of_mem_fanLogForms {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {p : ℕ} {η : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) p} (hη : η ∈ fanLogForms R Φ p) :
    DeRham.d R _ p η = 0 := by
  obtain ⟨z, hz⟩ := (fanLogFormsEquiv R hreg hcomp p).surjective ⟨η, hη⟩
  have hz' : η = (fanLogFormsEquiv R hreg hcomp p z).val := (congrArg Subtype.val hz).symm
  have h0 : ∀ w, DeRham.d R _ p (fanLogFormsEquiv R hreg hcomp p w).val = 0 := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => rw [LinearEquiv.map_add, Submodule.coe_add, map_add, hx, hy, add_zero]
  exact hz' ▸ h0 z

/-- Rank formula `finrank R H⁰(X_Φ, Ω^p(log D)) = (finrank ℤ N).choose p`. -/
theorem finrank_fanLogForms [StrongRankCondition R] {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (p : ℕ) :
    Module.finrank R (fanLogForms R Φ p) = (Module.finrank ℤ N).choose p := by
  have _ : Module.Free ℤ N := Φ.lattice.free; have _ : Module.Finite ℤ N := Φ.lattice.finite
  let b := (Module.Free.chooseBasis ℤ N).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm)
  rw [(fanLogFormsEquiv R hreg hcomp p).symm.finrank_eq,
    Module.finrank_eq_card_basis (((dualBasisInt b).exteriorPower p).baseChange R),
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

end GlobalSections

section VolumeForm

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {n : ℕ}

/-- The canonical toric volume form `dz₁/z₁ ∧ ⋯ ∧ dzₙ/zₙ` attached to a basis of `N`. -/
noncomputable def toricVolumeForm (b : Module.Basis (Fin n) ℤ N) :
    DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) n :=
  torusDlog R N n (exteriorPower.ιMulti ℤ n fun k ↦ (b.coord k).toAddMonoidHom)

theorem toricVolumeForm_mem_toricLogForms (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) (b : Module.Basis (Fin n) ℤ N) :
    toricVolumeForm R b ∈ toricLogForms R hi hσ.toIsToricCone n :=
  torusDlog_mem_toricLogForms R hi hσ n _
theorem toricVolumeForm_mem_fanLogForms {Φ : Fan i} (hreg : Φ.IsRegular)
    (b : Module.Basis (Fin n) ℤ N) : toricVolumeForm R b ∈ fanLogForms R Φ n :=
  torusDlog_mem_fanLogForms hreg n _

@[instance_reducible]
private def uniquePowersetCardSelf (n : ℕ) : Unique (Set.powersetCard (Fin n) n) :=
  ⟨⟨Finset.univ, by simp⟩, fun I ↦
    Subtype.ext <| Finset.eq_univ_of_card _ <| (Set.powersetCard.card_eq I).trans
      (Fintype.card_fin n).symm⟩

private noncomputable def topExteriorEquiv (b : Module.Basis (Fin n) ℤ N) :
    ℤ ≃ₗ[ℤ] ⋀[ℤ]^n (N →+ ℤ) :=
  let _ := uniquePowersetCardSelf n
  (Module.Basis.singleton (Set.powersetCard (Fin n) n) ℤ).equiv
    ((dualBasisInt b).exteriorPower n) (Equiv.refl _)

/-- On a complete regular fan, global logarithmic top forms are `R • toricVolumeForm R b`. -/
noncomputable def fanLogFormsTopEquiv {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (b : Module.Basis (Fin n) ℤ N) : R ≃ₗ[R] fanLogForms R Φ n :=
  (AlgebraTensorModule.rid ℤ R R).symm.trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl R R) (topExteriorEquiv b)).trans
      (fanLogFormsEquiv R hreg hcomp n))

@[simp] theorem coe_fanLogFormsTopEquiv_apply {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (b : Module.Basis (Fin n) ℤ N) (r : R) :
    (fanLogFormsTopEquiv R hreg hcomp b r : DeRham.Forms R (AddMonoidAlgebra R (N →+ ℤ)) n) =
      r • toricVolumeForm R b := by
  let _ := uniquePowersetCardSelf n
  have hemb := Finset.orderEmbOfFin_unique (by simp : (Finset.univ : Finset (Fin n)).card = n)
    (fun _ ↦ Finset.mem_univ _) fun _ _ h ↦ h
  simp only [fanLogFormsTopEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.rid_symm_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, coe_fanLogFormsEquiv_tmul,
    topExteriorEquiv, toricVolumeForm]
  congr 1; congr 1
  rw [← Module.Basis.singleton_apply (Set.powersetCard (Fin n) n) ℤ default,
    Module.Basis.equiv_apply, Equiv.refl_apply]
  change ((dualBasisInt b).exteriorPower n) ⟨Finset.univ, by simp⟩ = _
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext k; simp only [Function.comp_apply, dualBasisInt_apply]
  congr 2; exact (congrFun hemb k).symm

end VolumeForm

section Examples

variable (R : Type*) [CommRing R]

/-- On `ℙ¹` over any commutative ring `R`, `H⁰(ℙ¹, Ω¹(log {0, ∞})) ≃ₗ[R] R`. -/
noncomputable def projectiveLineFanLogFormsOneEquiv : R ≃ₗ[R] fanLogForms R projectiveLineFan 1 :=
  fanLogFormsTopEquiv R isRegular_projectiveLineFan isComplete_projectiveLineFan
    (Pi.basisFun ℤ (Fin 1))

/-- In characteristic `p`, `torusDlog` kills `p`-multiples in `⋀[ℤ]^q M` after extending scalars
to `R`. -/
theorem toricGlobalLogMap_tmul_nsmul_eq_zero_of_charP (p : ℕ) [CharP R p]
    {N : Type*} [AddCommGroup N] (q : ℕ) (ω : ⋀[ℤ]^q (N →+ ℤ)) :
    toricGlobalLogMap R N q ((1 : R) ⊗ₜ[ℤ] (p • ω)) = 0 := by
  rw [toricGlobalLogMap_tmul, one_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul R,
    CharP.cast_eq_zero R p, zero_smul]

private theorem isComplete_pointFan : pointFan.IsComplete := (Fan.isComplete_iff _).2 fun x ↦
    ⟨⊥, (mem_pointFan_cones ⊥).2 rfl, Subsingleton.elim x 0 ▸ Submodule.zero_mem _⟩

/-- For the rank-zero torus fan `pointFan`, `H⁰(Spec R, Ω⁰(log ∅)) ≃ₗ[R] R`. -/
noncomputable def pointFanLogFormsZeroEquiv : R ≃ₗ[R] fanLogForms R pointFan 0 :=
  fanLogFormsTopEquiv R isRegular_pointFan isComplete_pointFan (Pi.basisFun ℤ (Fin 0))

end Examples

end TauCeti.Toric
