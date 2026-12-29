/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.NumberTheory.Padics.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Topological `ℤ_[p]`-modules and their additive groups

A continuous additive map `f : E →+ F` between topological `ℤ_[p]`-modules with `F` Hausdorff is
automatically `ℤ_[p]`-linear: for fixed `x`, the continuous maps `c ↦ f (c • x)` and `c ↦ c • f x`
agree on the dense subset `ℕ` of `ℤ_[p]`, and two continuous maps into a Hausdorff space that agree
on a dense set are equal. So the `ℤ_[p]`-module structure of a Hausdorff topological
`ℤ_[p]`-module is determined by its topological group structure, and continuous additive maps and
isomorphisms between such modules can be treated as continuous `ℤ_[p]`-linear ones. In the
automatic-linearity and rank results, the codomain `F` is assumed Hausdorff.

This file adapts `Mathlib/Topology/Instances/RealVectorSpace.lean` (Yury Kudryashov) from `ℝ` to
`ℤ_[p]`: `TauCeti.map_padicInt_smul`, `AddMonoidHom.toPadicIntLinearMap`, and
`AddEquiv.toPadicIntLinearEquiv` are the `ℤ_[p]` counterparts of `map_real_smul`,
`AddMonoidHom.toRealLinearMap`, and `AddEquiv.toRealLinearEquiv`.

In particular the rank of a finite free `ℤ_[p]`-module is a topological invariant: a continuous
additive isomorphism between two such modules preserves `Module.finrank`, and `ℤ_[p] ^ r` and
`ℤ_[p] ^ r'` are topologically isomorphic groups only when `r = r'`.

## Main results

* `TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso`: closed additive subgroups are precisely
  closed submodules. This correspondence needs neither compactness nor separation: closedness
  and density of the natural-number scalars give stability under all `ℤ_[p]`-scalars.
* `TauCeti.map_padicInt_smul`: a continuous additive map between topological `ℤ_[p]`-modules
  with Hausdorff codomain commutes with scalar multiplication by `ℤ_[p]`.
* `TauCeti.map_padic_smul` gives the corresponding result for topological `ℚ_[p]`-modules.
* `AddMonoidHom.toPadicLinearMap` bundles this map over `ℚ_[p]`, and
  `AddMonoidHom.coe_toPadicLinearMap` recovers the original function.
* `AddMonoidHom.toPadicIntLinearMap`, `AddEquiv.toPadicIntLinearEquiv`: the resulting continuous
  `ℤ_[p]`-linear map and continuous `ℤ_[p]`-linear equivalence.
* `AddEquiv.finrank_padicInt_eq`: a continuous additive isomorphism preserves the `ℤ_[p]`-rank.
* `ContinuousMulEquiv.lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi`: topologically
  isomorphic finite products of the additive group of p-adic integers have equal coordinate ranks.
* `Submodule.torsion_padicInt`: the torsion submodule of a `ℤ_[p]`-module is its torsion subgroup.
  This is purely algebraic, the `ℤ_[p]` counterpart of `Submodule.torsion_int`.
* `PadicInt.smul_eq_appr_nsmul`: on an element killed by `p ^ n`, a `p`-adic integer acts as its
  approximation modulo `p ^ n`, a natural number. This is purely algebraic as well.
* `PadicInt.map_smul_of_pow_smul_eq_zero`: so an additive map commutes with the action of `ℤ_[p]`
  on an element killed by `p ^ n`.
* `TauCeti.restrictScalars_pPowerTorsion`: over `ℤ_p`, the `p`-power torsion is the whole torsion
  submodule.
* `TauCeti.isTorsionFree_quotient_pPowerTorsion`: modulo its `p`-power torsion, a `ℤ_p`-module
  is torsion-free.
* `TauCeti.isLocalizedModule_powers_of_nonZeroDivisors_padicInt`: a localization of
  `ℤ_p`-modules at the nonzero divisors is one at the powers of `p`.
* `LinearMap.padicIntCodRestrict`: a `ℚ_[p]`-valued `ℤ_[p]`-linear map with values in
  `ℤ_[p]`, as a `ℤ_[p]`-valued functional.
* `TauCeti.instContinuousConstSMulPadicInt`, `TauCeti.instContinuousSMulPadicInt`: `ℤ_[p]` acts
  continuously on a topological `ℚ_[p]`-module through `ℚ_[p]`.
* `TauCeti.mem_padicInt_pow_smul_top_iff`, `TauCeti.isOpen_padicInt_pow_smul_top`: for a
  `ℤ_p`-submodule `T` of a `ℚ_p`-module, a vector `t` of `T` lies in `pⁿT` exactly when
  `p⁻ⁿ t ∈ T`, so `pⁿT` is open in `T` when `T` is open, and `T/pⁿT` is then discrete.
* `Module.Basis.mem_span_padicInt_iff_norm_repr_le_one`: the `ℤ_p`-span of a `ℚ_p`-basis is the
  set of vectors whose coordinates have norm at most `1`.
* `Module.Basis.isOpen_span_padicInt_of_continuous_coord`: the `ℤ_p`-span of a finite
  `ℚ_p`-basis with continuous coordinate functionals is open.
* `Module.Basis.isOpen_span_padicInt`: the `ℤ_p`-span of a `ℚ_p`-basis of a finite-dimensional
  Hausdorff topological vector space is open.
* `TauCeti.smul_comm_padic`: a continuous distributive action on a Hausdorff topological
  `ℚ_p`-module commutes with `ℚ_p`.
* `TauCeti.padicInt_smul_eq_padic_smul`: a continuous `ℤ_p`-action on a Hausdorff topological
  `ℚ_p`-module is the restriction of the `ℚ_p`-action.
-/

public section

section

variable {p : ℕ} [Fact p.Prime]
  {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [TopologicalSpace E] [ContinuousSMul ℚ_[p] E]
  {F : Type*} [AddCommGroup F] [Module ℚ_[p] F] [TopologicalSpace F] [ContinuousSMul ℚ_[p] F]
  [T2Space F]

/-- A continuous additive map between topological `ℚ_[p]`-modules with Hausdorff codomain
is `ℚ_[p]`-linear. -/
theorem TauCeti.map_padic_smul {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (f : G) (hf : Continuous f) (c : ℚ_[p]) (x : E) : f (c • x) = c • f x := by
  refine (Padic.denseRange_ratCast p).induction_on c (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact fun r ↦ map_ratCast_smul f ℚ_[p] ℚ_[p] r x

variable (p)

/-- View a continuous additive homomorphism between topological `ℚ_[p]`-modules with
Hausdorff codomain as a continuous `ℚ_[p]`-linear map. -/
def AddMonoidHom.toPadicLinearMap (f : E →+ F) (hf : Continuous f) : E →L[ℚ_[p]] F :=
  { f with cont := hf, map_smul' := TauCeti.map_padic_smul f hf }

/-- Bundling a continuous additive homomorphism over `ℚ_[p]` preserves its underlying function. -/
@[simp]
theorem AddMonoidHom.coe_toPadicLinearMap (f : E →+ F) (hf : Continuous f) :
    ⇑(f.toPadicLinearMap p hf) = f :=
  (rfl)

end

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
  {F : Type*} [AddCommMonoid F] [TopologicalSpace F] [T2Space F]

section

variable {p : ℕ} [Fact p.Prime] [Module ℤ_[p] E] [ContinuousSMul ℤ_[p] E] [Module ℤ_[p] F]
  [ContinuousSMul ℤ_[p] F]

/-- A continuous additive map between two topological `ℤ_[p]`-modules, the codomain being
Hausdorff, is `ℤ_[p]`-linear. -/
theorem TauCeti.map_padicInt_smul {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F] (f : G)
    (hf : Continuous f) (c : ℤ_[p]) (x : E) : f (c • x) = c • f x :=
  suffices (fun c : ℤ_[p] ↦ f (c • x)) = fun c : ℤ_[p] ↦ c • f x from congr_fun this c
  PadicInt.denseRange_natCast.equalizer (hf.comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const) (funext fun n ↦ by simp [Nat.cast_smul_eq_nsmul])

/-- A continuous additive isomorphism between topological `ℤ_[p]`-modules, the codomain being
Hausdorff, preserves the `ℤ_[p]`-rank: the rank of a finite free `ℤ_[p]`-module is a topological
invariant. -/
theorem AddEquiv.finrank_padicInt_eq (e : E ≃+ F) (he : Continuous e) :
    Module.finrank ℤ_[p] E = Module.finrank ℤ_[p] F :=
  LinearEquiv.finrank_eq (e.toLinearEquiv (TauCeti.map_padicInt_smul e he))

end

section ClosedSubgroups

variable (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

/-- A closed additive subgroup of a topological `ℤ_[p]`-module is stable under `ℤ_[p]`-scalars.
No separation or compactness hypothesis is needed. -/
theorem ClosedAddSubgroup.padicInt_smul_mem (H : ClosedAddSubgroup M) {x : M}
    (hx : x ∈ H) (c : ℤ_[p]) : c • x ∈ H := by
  refine PadicInt.denseRange_natCast.induction_on c ?_ fun n ↦ ?_
  · exact H.isClosed'.preimage (continuous_id.smul continuous_const)
  · rw [Nat.cast_smul_eq_nsmul]
    exact H.toAddSubgroup.nsmul_mem hx n

/-- The closed `ℤ_[p]`-submodule with the same carrier as a closed additive subgroup. -/
def ClosedAddSubgroup.toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    ClosedSubmodule ℤ_[p] M where
  toSubmodule :=
    { H.toAddSubgroup with smul_mem' := fun c _ hx ↦ H.padicInt_smul_mem p hx c }
  isClosed' := H.isClosed'

@[simp]
theorem ClosedAddSubgroup.coe_toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    (H.toPadicIntSubmodule p : Set M) = H :=
  (rfl)

@[simp]
theorem ClosedAddSubgroup.mem_toPadicIntSubmodule (H : ClosedAddSubgroup M) {x : M} :
    x ∈ H.toPadicIntSubmodule p ↔ x ∈ H :=
  Iff.rfl

@[simp]
theorem ClosedAddSubgroup.toAddSubgroup_toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    (H.toPadicIntSubmodule p).toSubmodule.toAddSubgroup = H.toAddSubgroup :=
  (rfl)

/-- Closed additive subgroups and closed `ℤ_[p]`-submodules of a topological `ℤ_[p]`-module
are the same ordered collection of subsets. -/
noncomputable def TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso :
    ClosedAddSubgroup M ≃o ClosedSubmodule ℤ_[p] M where
  toFun H := H.toPadicIntSubmodule p
  invFun S := ⟨S.toSubmodule.toAddSubgroup, S.isClosed⟩
  left_inv H := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso_apply (H : ClosedAddSubgroup M) :
    closedAddSubgroupPadicIntSubmoduleOrderIso p H = H.toPadicIntSubmodule p :=
  (rfl)

@[simp]
theorem TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso_symm_toAddSubgroup
    (S : ClosedSubmodule ℤ_[p] M) :
    ((closedAddSubgroupPadicIntSubmoduleOrderIso p).symm S).toAddSubgroup =
      S.toSubmodule.toAddSubgroup :=
  (rfl)

@[simp]
theorem TauCeti.mem_closedAddSubgroupPadicIntSubmoduleOrderIso_symm
    (S : ClosedSubmodule ℤ_[p] M) {x : M} :
    x ∈ (closedAddSubgroupPadicIntSubmoduleOrderIso p).symm S ↔ x ∈ S :=
  Iff.rfl

end ClosedSubgroups

section

variable (p : ℕ) [Fact p.Prime] [Module ℤ_[p] E] [ContinuousSMul ℤ_[p] E] [Module ℤ_[p] F]
  [ContinuousSMul ℤ_[p] F]

/-- Reinterpret a continuous additive homomorphism between two topological `ℤ_[p]`-modules, the
codomain being Hausdorff, as a continuous `ℤ_[p]`-linear map. The prime is explicit because the
map does not determine it. -/
def AddMonoidHom.toPadicIntLinearMap (f : E →+ F) (hf : Continuous f) : E →L[ℤ_[p]] F :=
  ⟨{ toFun := f
     map_add' := f.map_add
     map_smul' := TauCeti.map_padicInt_smul f hf }, hf⟩

@[simp]
theorem AddMonoidHom.coe_toPadicIntLinearMap (f : E →+ F) (hf : Continuous f) :
    ⇑(f.toPadicIntLinearMap p hf) = f :=
  (rfl)

/-- Reinterpret a continuous additive equivalence between two topological `ℤ_[p]`-modules, the
codomain being Hausdorff, as a continuous `ℤ_[p]`-linear equivalence. The prime is explicit
because the equivalence does not determine it. -/
def AddEquiv.toPadicIntLinearEquiv (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : E ≃L[ℤ_[p]] F :=
  -- Reuse the continuous linear map to keep the supplied functions computable.
  { e, e.toAddMonoidHom.toPadicIntLinearMap p h₁ with
    continuous_toFun := h₁
    continuous_invFun := h₂ }

@[simp]
theorem AddEquiv.coe_toPadicIntLinearEquiv (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : ⇑(e.toPadicIntLinearEquiv p h₁ h₂) = e :=
  (rfl)

@[simp]
theorem AddEquiv.coe_toPadicIntLinearEquiv_symm (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : ⇑(e.toPadicIntLinearEquiv p h₁ h₂).symm = e.symm :=
  (rfl)

end

section ProductRank

open Multiplicative Module

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v}

namespace ContinuousMonoidHom

variable (f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (κ → ℤ_[p]))

private noncomputable def productLinearMap : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (κ → ℤ_[p]) :=
  let g := ContinuousAddMonoidHom.toMultiplicative.symm f
  (g.toAddMonoidHom.toPadicIntLinearMap p g.continuous).toLinearMap

private theorem coe_productLinearMap :
    ⇑(productLinearMap f) = Multiplicative.toAdd ∘ f ∘ Multiplicative.ofAdd := by
  funext x
  simp only [productLinearMap, ContinuousLinearMap.coe_coe,
    AddMonoidHom.coe_toPadicIntLinearMap, ContinuousAddMonoidHom.coe_toAddMonoidHom,
    Function.comp_apply]
  exact ContinuousAddMonoidHom.toMultiplicative_symm_apply_apply f x

private theorem productLinearMap_injective_iff :
    Function.Injective (productLinearMap f) ↔ Function.Injective f := by
  rw [coe_productLinearMap, Equiv.comp_injective, Equiv.injective_comp]

private theorem productLinearMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (productLinearMap f) := by
  rwa [coe_productLinearMap, Equiv.comp_surjective, Equiv.surjective_comp]

/-- A continuous injective group homomorphism into a finite power of the additive group of p-adic
integers can only increase the coordinate rank. In particular its source also has finite rank. -/
theorem lift_cardinalMk_le_of_injective_padicIntPi [Finite κ] (hf : Function.Injective f) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Cardinal.mk κ) := by
  classical
  have hl := (productLinearMap_injective_iff f).mpr hf
  have : Finite ι := ((Pi.linearIndependent_single_one ι ℤ_[p]).map' _
    (LinearMap.ker_eq_bot.mpr hl)).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_injective _ hl

/-- A continuous surjective group homomorphism from a finite power of the additive group of p-adic
integers can only decrease the coordinate rank. In particular its target also has finite rank. -/
theorem lift_cardinalMk_le_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f) :
    Cardinal.lift.{u} (Cardinal.mk κ) ≤ Cardinal.lift.{v} (Cardinal.mk ι) := by
  classical
  have hl := productLinearMap_surjective f hf
  have : Module.Finite ℤ_[p] (κ → ℤ_[p]) := Module.Finite.of_surjective _ hl
  have : Finite κ := (Pi.linearIndependent_single_one κ ℤ_[p]).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_surjective _ hl

/-- A continuous surjective group homomorphism between finite powers of the additive group of p-adic
integers of equal rank is injective. -/
theorem injective_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f)
    (h : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ)) :
    Function.Injective f := by
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.mp h
  have : Finite κ := Finite.of_equiv ι σ
  let e := LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] σ.symm
  exact (productLinearMap_injective_iff f).mp
    (OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective
      (productLinearMap_surjective f hf))

end ContinuousMonoidHom

namespace ContinuousMulEquiv

/-- Coordinate rank is an invariant of the topological group in finite rank, even for index
types in different universes. -/
theorem lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi [Finite ι]
    (e : Multiplicative (ι → ℤ_[p]) ≃ₜ* Multiplicative (κ → ℤ_[p])) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  have hle := e.toContinuousMonoidHom.lift_cardinalMk_le_of_surjective_padicIntPi e.surjective
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (Cardinal.lift_lt_aleph0.mp (hle.trans_lt (by simp)))
  exact le_antisymm
    (e.symm.toContinuousMonoidHom.lift_cardinalMk_le_of_surjective_padicIntPi e.symm.surjective)
    hle

end ContinuousMulEquiv

end ProductRank

section Torsion

variable (p : ℕ) [hp : Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- **The torsion submodule of a `ℤ_[p]`-module is its torsion subgroup.** This is the `ℤ_[p]`
analogue of `Submodule.torsion_int`. -/
theorem Submodule.torsion_padicInt :
    (torsion ℤ_[p] M).toAddSubgroup = AddCommGroup.torsion M := by
  -- A nonzero `p`-adic integer is a unit times a power of `p`, so an element it kills is killed
  -- by a positive integer; conversely a positive integer is a nonzero `p`-adic integer.
  ext x
  simp only [mem_toAddSubgroup, mem_torsion_iff, AddCommGroup.mem_torsion]
  constructor
  · rintro ⟨⟨a, ha⟩, hax⟩
    have ha0 : a ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨a, ha⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ a.valuation, pow_pos hp.out.pos _, ?_⟩
    -- `p ^ v(a)` is `a` divided by its unit part.
    have hpow : ((p ^ a.valuation : ℕ) : ℤ_[p]) = ↑(PadicInt.unitCoeff ha0)⁻¹ * a := by
      rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
      exact PadicInt.unitCoeff_spec ha0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], hpow, mul_smul]
    simpa using hax
  · intro hx
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')⟩,
      by simpa [Nat.cast_smul_eq_nsmul] using hnx⟩

variable {p} in
/-- **`ℤ_[p]` acts through its approximations on an element killed by `p ^ n`**: if
`p ^ n • x = 0`, then `a • x = a.appr n • x` for every `a ∈ ℤ_[p]`, where the natural number
`a.appr n` is congruent to `a` modulo `p ^ n`. So on a `ℤ_[p]`-module killed by `p ^ n` every
additive map commutes with the action of `ℤ_[p]` through `ℤ/p^n`. -/
theorem PadicInt.smul_eq_appr_nsmul (a : ℤ_[p]) {n : ℕ} {x : M} (hx : (p : ℤ_[p]) ^ n • x = 0) :
    a • x = a.appr n • x := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n a)
  rw [← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_smul, ← hb, mul_smul, hx, smul_zero]

variable {p} in
/-- **Additive maps commute with the action of `ℤ_[p]` on elements killed by `p ^ n`**: if
`p ^ n • x = 0`, then `f (a • x) = a • f x` for every additive map `f` to a `ℤ_[p]`-module and
every `a ∈ ℤ_[p]`, both sides being `a.appr n • f x`. So an additive map between `ℤ_[p]`-modules
killed by `p ^ n` is `ℤ_[p]`-linear. -/
theorem PadicInt.map_smul_of_pow_smul_eq_zero {N F : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (a : ℤ_[p]) {n : ℕ} {x : M}
    (hx : (p : ℤ_[p]) ^ n • x = 0) : f (a • x) = a • f x := by
  have hfx : (p : ℤ_[p]) ^ n • f x = 0 := by
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zero] using congrArg f hx
  rw [a.smul_eq_appr_nsmul hx, map_nsmul, a.smul_eq_appr_nsmul hfx]

variable {p} in
/-- Every additive map between `ℤ_[p]`-modules with `p`-adically separated target commutes
with scalar multiplication. No continuity assumption is needed. -/
theorem PadicInt.map_smul_of_isHausdorff {N F : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) N] [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (c : ℤ_[p]) (x : M) : f (c • x) = c • f x := by
  apply (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal ℤ_[p])).mpr
  intro k
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k c)
  rw [SModEq.sub_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    show c = (c.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * b from sub_eq_iff_eq_add'.mp hb]
  simp only [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_add,
    map_nsmul, add_sub_add_left_eq_sub]
  rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- Over `ℤ_p`, the `p`-power torsion is the whole torsion submodule: a nonzero `p`-adic integer is
a unit times a power of `p`. -/
@[simp]
theorem restrictScalars_pPowerTorsion {A : Type*} [Semiring A] [Module A M] [SMul ℤ_[p] A]
    [IsScalarTower ℤ_[p] A M] :
    (pPowerTorsion p A M).restrictScalars ℤ_[p] = Submodule.torsion ℤ_[p] M := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_pPowerTorsion_iff, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    refine ⟨⟨(p : ℤ_[p]) ^ k, pow_mem (mem_nonZeroDivisors_of_ne_zero hp) k⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hk]
  · rintro ⟨⟨r, hr⟩, hrx⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    refine ⟨r.valuation, ?_⟩
    -- `p ^ v(r)` is `r` divided by its unit part.
    have hpow : (p : ℤ_[p]) ^ r.valuation = ↑(PadicInt.unitCoeff hr0)⁻¹ * r := by
      rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]
      exact PadicInt.unitCoeff_spec hr0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, hpow, mul_smul, ← Submonoid.mk_smul _ hr, hrx,
      smul_zero]

/-- Modulo its `p`-power torsion, a module over `ℤ_p` is torsion-free: the quotient is the quotient
by the whole torsion submodule. -/
noncomputable instance isTorsionFree_quotient_pPowerTorsion {A : Type*} [Ring A] [Module A M]
    [SMul ℤ_[p] A]
    [IsScalarTower ℤ_[p] A M] :
    Module.IsTorsionFree ℤ_[p] (M ⧸ pPowerTorsion p A M) :=
  let e := (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] (pPowerTorsion p A M)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ restrictScalars_pPowerTorsion
  e.injective.moduleIsTorsionFree _ (map_smul e)

/-- **Localizing at the nonzero divisors of `ℤ_p` is localizing at the powers of `p`.** Every
nonzero `s ∈ ℤ_p` is a unit times a power of `p`, so a localization of a `ℤ_p`-module at the nonzero
divisors is one at the powers of `p`: the colimit of `M →p M →p ⋯`. -/
theorem isLocalizedModule_powers_of_nonZeroDivisors_padicInt {M' : Type*} [AddCommGroup M']
    [Module ℤ_[p] M'] (f : M →ₗ[ℤ_[p]] M') [IsLocalizedModule (nonZeroDivisors ℤ_[p]) f] :
    IsLocalizedModule (Submonoid.powers (p : ℤ_[p])) f :=
  IsLocalizedModule.of_isLocalizedModule_of_le_of_exists_mul_mem _ (nonZeroDivisors ℤ_[p])
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (fun s ↦ ⟨↑(PadicInt.unitCoeff (nonZeroDivisors.coe_ne_zero s))⁻¹, (s : ℤ_[p]).valuation,
      by rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]; exact PadicInt.unitCoeff_spec _⟩) f

end TauCeti

end Torsion

section IntegralFunctional

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]

/-- A `ℚ_[p]`-valued `ℤ_[p]`-linear map whose values lie in `ℤ_[p]`, as a `ℤ_[p]`-valued
functional. -/
def _root_.LinearMap.padicIntCodRestrict (Φ : X →ₗ[ℤ_[p]] ℚ_[p])
    (h : ∀ x, Φ x ∈ (1 : Submodule ℤ_[p] ℚ_[p])) : Module.Dual ℤ_[p] X where
  toFun x := ⟨Φ x, by
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp (h x)
    rw [← hy]
    exact y.property⟩
  map_add' x y := Subtype.ext (map_add Φ x y)
  map_smul' c x := Subtype.ext (map_smul Φ c x)

@[simp]
theorem _root_.LinearMap.coe_padicIntCodRestrict_apply (Φ : X →ₗ[ℤ_[p]] ℚ_[p])
    (h : ∀ x, Φ x ∈ (1 : Submodule ℤ_[p] ℚ_[p])) (x : X) :
    (Φ.padicIntCodRestrict h x : ℚ_[p]) = Φ x :=
  (rfl)

end TauCeti

end IntegralFunctional

section RationalLattices

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]

/-- `ℤ_[p]` acts continuously on a topological `ℚ_[p]`-module through `ℚ_[p]`. -/
instance instContinuousConstSMulPadicInt [ContinuousConstSMul ℚ_[p] V] :
    ContinuousConstSMul ℤ_[p] V :=
  IsScalarTower.continuousConstSMul ℤ_[p] ℚ_[p] V

/-- `ℤ_[p]` acts jointly continuously on a topological `ℚ_[p]`-module through `ℚ_[p]`. -/
instance instContinuousSMulPadicInt [ContinuousSMul ℚ_[p] V] : ContinuousSMul ℤ_[p] V :=
  IsScalarTower.continuousSMul ℚ_[p]

open scoped Pointwise

omit [TopologicalSpace V] in
/-- The `p`-adic integer `pⁿ` acts on a `ℚ_[p]`-module as the `p`-adic number `pⁿ`. -/
theorem padicInt_pow_smul_eq_padic_pow_smul (n : ℕ) (v : V) :
    (p : ℤ_[p]) ^ n • v = (p : ℚ_[p]) ^ n • v := by
  rw [← algebraMap_smul ℚ_[p]]
  simp

omit [TopologicalSpace V] in
/-- Multiplication by the `p`-adic integer `pⁿ` is bijective on a `ℚ_[p]`-module. -/
theorem bijective_padicInt_pow_smul (n : ℕ) :
    Function.Bijective fun v : V ↦ (p : ℤ_[p]) ^ n • v := by
  simp only [padicInt_pow_smul_eq_padic_pow_smul]
  exact MulAction.bijective (β := V) (Units.mk0 ((p : ℚ_[p]) ^ n) (pow_ne_zero _ (NeZero.ne _)))

omit [TopologicalSpace V] in
/-- For a `ℤ_[p]`-submodule `T` of a `ℚ_[p]`-module `V`, a vector `t` of `T` lies in `pⁿT` exactly
when `p⁻ⁿ • t` lies in `T`. -/
theorem mem_padicInt_pow_smul_top_iff {T : Submodule ℤ_[p] V} {n : ℕ} {t : T} :
    t ∈ (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) ↔ ((p : ℚ_[p]) ^ n)⁻¹ • (t : V) ∈ T := by
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩
    rw [Submodule.coe_smul, padicInt_pow_smul_eq_padic_pow_smul, inv_smul_smul₀ hp]
    exact b.property
  · intro h
    refine ⟨⟨_, h⟩, Submodule.mem_top, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, padicInt_pow_smul_eq_padic_pow_smul, smul_inv_smul₀ hp]

/-- For an open `ℤ_[p]`-submodule `T` of a topological `ℚ_[p]`-module, `pⁿT` is open in `T`, so
`T/pⁿT` is discrete. -/
theorem isOpen_padicInt_pow_smul_top [ContinuousConstSMul ℚ_[p] V] {T : Submodule ℤ_[p] V}
    (hT : IsOpen (T : Set V)) (n : ℕ) :
    IsOpen (((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) : Submodule ℤ_[p] T) : Set T) := by
  have h : (((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) : Submodule ℤ_[p] T) : Set T) =
      (fun t : T ↦ ((p : ℚ_[p]) ^ n)⁻¹ • (t : V)) ⁻¹' T := by
    ext t
    exact mem_padicInt_pow_smul_top_iff
  rw [h]
  exact hT.preimage ((continuous_const_smul _).comp continuous_subtypeVal)

end TauCeti

namespace Module.Basis

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V] {ι : Type*}

/-- A vector lies in the `ℤ_[p]`-span of a `ℚ_[p]`-basis exactly when all its coordinates have
norm at most `1`. -/
theorem mem_span_padicInt_iff_norm_repr_le_one (b : Module.Basis ι ℚ_[p] V) (v : V) :
    v ∈ Submodule.span ℤ_[p] (Set.range b) ↔ ∀ i, ‖b.repr v i‖ ≤ 1 := by
  rw [b.mem_span_iff_repr_mem ℤ_[p]]
  refine forall_congr' fun i ↦ ⟨?_, fun h ↦ ⟨⟨_, h⟩, PadicInt.algebraMap_apply _⟩⟩
  rintro ⟨x, hx⟩
  rw [← hx, PadicInt.algebraMap_apply, ← PadicInt.norm_def]
  exact x.norm_le_one

/-- The `ℤ_[p]`-span of a finite `ℚ_[p]`-basis whose coordinate functionals are continuous is
open: it is the finite intersection of the preimages of the open unit ball under the
coordinates. -/
theorem isOpen_span_padicInt_of_continuous_coord [TopologicalSpace V] [Finite ι]
    (b : Module.Basis ι ℚ_[p] V) (hb : ∀ i, Continuous (b.coord i)) :
    IsOpen (Submodule.span ℤ_[p] (Set.range b) : Set V) := by
  have h : (Submodule.span ℤ_[p] (Set.range b) : Set V) =
      ⋂ i, (b.coord i) ⁻¹' Metric.closedBall 0 1 := by
    ext v
    simp [mem_span_padicInt_iff_norm_repr_le_one]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage (hb i)

/-- The `ℤ_[p]`-span of a `ℚ_[p]`-basis of a finite-dimensional Hausdorff topological vector
space is open. -/
theorem isOpen_span_padicInt [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℚ_[p] V] [T2Space V] [Finite ι] (b : Module.Basis ι ℚ_[p] V) :
    IsOpen (Submodule.span ℤ_[p] (Set.range b) : Set V) :=
  have := Module.Finite.of_basis b
  b.isOpen_span_padicInt_of_continuous_coord fun _ ↦ LinearMap.continuous_of_finiteDimensional _

end Module.Basis

end RationalLattices

section ContinuousActions

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
  [Module ℚ_[p] V] [ContinuousSMul ℚ_[p] V]

/-- A continuous action on a Hausdorff topological `ℚ_[p]`-module that distributes over addition
commutes with `ℚ_[p]`: `c • ·` is additive, hence `ℚ`-linear, and by continuity and density of
`ℚ` in `ℚ_[p]` it is `ℚ_[p]`-linear. -/
theorem smul_comm_padic {S : Type*} [DistribSMul S V] [ContinuousConstSMul S V] (c : S)
    (q : ℚ_[p]) (v : V) : c • q • v = q • c • v :=
  congrFun ((Padic.denseRange_ratCast p).equalizer
    ((continuous_const_smul c).comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const)
    (funext fun q ↦ map_ratCast_smul (DistribSMul.toAddMonoidHom V c) ℚ_[p] ℚ_[p] q v)) q

/-- A continuous `ℤ_[p]`-action on a Hausdorff topological `ℚ_[p]`-module is the restriction of
the `ℚ_[p]`-action: the two agree on `ℕ`, which is dense in `ℤ_[p]`. -/
theorem padicInt_smul_eq_padic_smul [Module ℤ_[p] V] [ContinuousSMul ℤ_[p] V] (c : ℤ_[p])
    (v : V) : c • v = (c : ℚ_[p]) • v := by
  simpa using (map_padicInt_smul (((smulAddHom ℚ_[p] V).flip v).comp
    (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom)
    (Continuous.congr (f := fun c : ℤ_[p] ↦ (c : ℚ_[p]) • v)
      (continuous_subtypeVal.smul continuous_const) fun c ↦ by simp) c 1).symm

end TauCeti

end ContinuousActions
