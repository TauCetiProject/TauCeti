/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction

import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# The Ax–Sen–Tate theorem

Let `L` be a field between `ℚ_p` and its algebraic closure `PadicAlgCl p`, and let
`G_L = Gal(PadicAlgCl p / L)` act on `ℂ_p = PadicComplex p` by the continuous extensions of its
elements (`TauCeti.NumberTheory.Padics.Complex.GaloisAction`). The **Ax–Sen–Tate theorem**
computes the fixed points: the elements of `ℂ_p` fixed by `G_L` are the closure of `L` in `ℂ_p`,
that is the completion of `L`.

The closure cannot be dropped: for the field `ℚ_p(μ_{p^∞})` the fixed points form its completion,
which is strictly larger. When `L` is finite over `ℚ_p` it is complete, hence closed in `ℂ_p`, and
the fixed points are exactly `L`; in particular the elements of `ℂ_p` fixed by `G_{ℚ_p}` are
`ℚ_p`, so that `ℂ_p` has no transcendental Galois invariants.

By infinite Galois theory the closure of a subgroup `H` of `G_{ℚ_p}` is the group `G_L`, with `L`
the fixed field of `H`, and `H` has the same fixed points as its closure, so the theorem also
computes the fixed points of every subgroup.

Every neighbourhood of `1` in `G_{ℚ_p}` contains `G_K` for some finite extension `K` of `ℚ_p`, and
every element of `PadicAlgCl p` has an open stabilizer, so the elements of `ℂ_p` fixed by all
`σ` near `1` are exactly those of `PadicAlgCl p`.

These are the specializations to `E = PadicAlgCl p`, whose completion is `ℂ_p`, of the general
Ax–Sen–Tate theorems `TauCeti.fixedPoints_algEquiv_completion_eq_closure`,
`TauCeti.fixedPoints_completion_eq_closure_fixedField` and
`TauCeti.fixedPoints_algEquiv_completion_eq_range` (`TauCeti.FieldTheory.Galois.AxSen`), which
deduce them from the Ax–Sen lemma: a fixed point is approximated by algebraic elements whose
conjugates are close to them, hence by elements of `L`.

## Main results

* `PadicComplex.fixedPoints_algEquiv_eq_closure`: the fixed points of `G_L` in `ℂ_p` are the
  closure of `L`.
* `PadicComplex.fixedPoints_eq_closure_fixedField`: the fixed points of a subgroup `H` of
  `G_{ℚ_p}` are the closure of the fixed field of `H`.
* `PadicComplex.fixedPoints_algEquiv_eq_range`: for `K` finite over `ℚ_p`, the fixed points of
  `G_K` in `ℂ_p` are `K`.
* `PadicComplex.mem_range_coe_iff_eventually_smul_eq`: an element of `ℂ_p` lies in
  `PadicAlgCl p` exactly when it is fixed by all `σ` near `1`.
* `PadicComplex.eventually_smul_comm`: every algebraic scalar `a : PadicAlgCl p` eventually
  commutes with the Galois action on `ℂ_p` near `1`.
* `PadicComplex.exists_mem_fixedField_of_forall_smul_eq`: every element of `ℂ_p` fixed by an open
  subgroup `H ≤ Gal(PadicAlgCl p / ℚ_p)` lies in `IntermediateField.fixedField H`.
* `PadicComplex.mem_range_coe_algHom`, `PadicComplex.eventually_smul_algHom_apply`: every
  `ℚ_p`-algebra homomorphism from an algebraic `ℚ_p`-algebra into `ℂ_p` lands in `PadicAlgCl p`,
  so each value is fixed by `Gal(PadicAlgCl p / ℚ_p)` near `1`.
* `PadicComplex.algHomOfPadicInt`: every `ℤ_p`-algebra map from a `ℚ_p`-algebra to `ℂ_p` is
  automatically a `ℚ_p`-algebra map.
* `PadicComplex.algHomEquivGal`: `ℚ_p`-algebra homomorphisms `PadicAlgCl p →ₐ[ℚ_p] ℂ_p`
  correspond bijectively to automorphisms in `Gal(PadicAlgCl p / ℚ_p)`.

## References

* J. Ax, *Zeros of polynomials over local fields — the Galois action*, J. Algebra 15 (1970),
  417–428.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.1.2, Proposition
  4.9.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.1,
  Proposition 2.1.2.

## Provenance

`PadicComplex.exists_mem_fixedField_of_forall_smul_eq` is adapted from
`New.Period.exists_mem_localFieldOf_of_forall_smul_eq` (`src/Lib/PadicHodge/TateSen.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open UniformSpace.Completion Topology

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The Ax–Sen–Tate theorem.** For every field `L` between `ℚ_p` and `PadicAlgCl p`, the
elements of `ℂ_p` fixed by `Gal(PadicAlgCl p / L)` are the closure of `L` in `ℂ_p`. -/
theorem fixedPoints_algEquiv_eq_closure (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    MulAction.fixedPoints (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) ℂ_[p] =
      closure (Set.range fun a : L ↦ ((a : PadicAlgCl p) : ℂ_[p])) :=
  TauCeti.fixedPoints_algEquiv_completion_eq_closure hp.out (PadicAlgCl.norm_p_lt_one p)

/-- **The Ax–Sen–Tate theorem for subgroups.** For a subgroup `H` of `Gal(PadicAlgCl p / ℚ_p)`,
the elements of `ℂ_p` fixed by `H` are the closure in `ℂ_p` of the fixed field of `H`. -/
theorem fixedPoints_eq_closure_fixedField (H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    MulAction.fixedPoints H ℂ_[p] =
      closure (Set.range fun a : IntermediateField.fixedField H ↦
        ((a : PadicAlgCl p) : ℂ_[p])) :=
  TauCeti.fixedPoints_completion_eq_closure_fixedField hp.out (PadicAlgCl.norm_p_lt_one p) H

/-- **The Ax–Sen–Tate theorem for finite extensions.** For a finite extension `K` of `ℚ_p` inside
`PadicAlgCl p`, the elements of `ℂ_p` fixed by `Gal(PadicAlgCl p / K)` are the elements of `K`. -/
theorem fixedPoints_algEquiv_eq_range (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] :
    MulAction.fixedPoints (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] =
      Set.range fun a : K ↦ ((a : PadicAlgCl p) : ℂ_[p]) :=
  TauCeti.fixedPoints_algEquiv_completion_eq_range ℚ_[p] hp.out (PadicAlgCl.norm_p_lt_one p)

/-- **The elements of `ℂ_p` fixed near `1` are the algebraic ones.** An element of `ℂ_p` lies in
`PadicAlgCl p` exactly when it is fixed by every `σ` in some neighbourhood of `1` in
`Gal(PadicAlgCl p / ℚ_p)`, that is, by some open subgroup. -/
theorem mem_range_coe_iff_eventually_smul_eq {x : ℂ_[p]} :
    x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ↔
      ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • x = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    filter_upwards [(stabilizer_isOpen_of_isIntegral y).mem_nhds (one_mem _)] with σ hσ
    rw [algEquiv_smul_coe, ← AlgEquiv.smul_def, MulAction.mem_stabilizer_iff.mp hσ]
  · -- Some finite extension `E` of `ℚ_p` has all of `Gal(PadicAlgCl p / E)` fixing `x`.
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp hx
    have hxE : x ∈ MulAction.fixedPoints (PadicAlgCl p ≃ₐ[E] PadicAlgCl p) ℂ_[p] := fun σ ↦ by
      rw [← algEquiv_restrictScalars_smul (R := ℚ_[p])]
      exact hE ((E.mem_fixingSubgroup_iff _).2 fun a ha ↦ σ.commutes ⟨a, ha⟩)
    obtain ⟨a, rfl⟩ := (fixedPoints_algEquiv_eq_range E).subset hxE
    exact ⟨a, rfl⟩

/-- Every algebraic scalar `a : PadicAlgCl p` eventually commutes with the Galois action on `ℂ_p`
near `1`. -/
theorem eventually_smul_comm (a : PadicAlgCl p) (c : ℂ_[p]) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • (a • c) = a • (σ • c) := by
  filter_upwards [mem_range_coe_iff_eventually_smul_eq.1 ⟨a, rfl⟩] with σ ha
  simp only [Algebra.smul_def, algEquiv_smul_mul, ← coe_eq, ha]

/-- If `H ≤ Gal(PadicAlgCl p / ℚ_p)` is an open subgroup (`(H : Set _) ∈ 𝓝 1`), then every
`x ∈ ℂ_p` fixed by `H` lies in `IntermediateField.fixedField H`. -/
theorem exists_mem_fixedField_of_forall_smul_eq
    (H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hH : (H : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ∈ 𝓝 1)
    {x : ℂ_[p]} (hx : ∀ σ ∈ H, σ • x = x) :
    ∃ a ∈ IntermediateField.fixedField H, ((a : PadicAlgCl p) : ℂ_[p]) = x := by
  obtain ⟨a, rfl⟩ := mem_range_coe_iff_eventually_smul_eq.mpr
    (Filter.mem_of_superset hH fun σ hσ ↦ hx σ hσ)
  refine ⟨a, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦
    UniformSpace.Completion.coe_injective (α := PadicAlgCl p) ?_, rfl⟩
  calc ((σ a : PadicAlgCl p) : ℂ_[p])
      = σ • ((a : PadicAlgCl p) : ℂ_[p]) :=
        (UniformSpace.Completion.algEquiv_smul_coe σ a).symm
    _ = ((a : PadicAlgCl p) : ℂ_[p]) := hx σ hσ

/-- Every `ℚ_p`-algebra homomorphism from an algebraic `ℚ_p`-algebra into `ℂ_p` takes values in
`PadicAlgCl p`. -/
theorem mem_range_coe_algHom {R : Type*} [Ring R] [Algebra ℚ_[p] R] [Algebra.IsAlgebraic ℚ_[p] R]
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (r : R) :
    γ r ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) :=
  mem_range_coe_of_isIntegral ((Algebra.IsAlgebraic.isAlgebraic r).isIntegral.map γ)

/-- Every value of a `ℚ_p`-algebra homomorphism from an algebraic `ℚ_p`-algebra into `ℂ_p` is fixed
by all elements of `Gal(PadicAlgCl p / ℚ_p)` near `1`. -/
theorem eventually_smul_algHom_apply {R : Type*} [Ring R] [Algebra ℚ_[p] R]
    [Algebra.IsAlgebraic ℚ_[p] R] (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (r : R) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • γ r = γ r :=
  mem_range_coe_iff_eventually_smul_eq.mp (mem_range_coe_algHom γ r)

/-- Any ring homomorphism `γ : R →+* ℂ_p` from a `ℚ_p`-algebra that agrees with
`ℤ_p → ℚ_p → ℂ_p` on `ℤ_p` is automatically a `ℚ_p`-algebra homomorphism, because `ℚ_p` is the
fraction field of `ℤ_p`. -/
def algHomOfPadicInt {R : Type*} [Ring R] [Algebra ℤ_[p] R] [Algebra ℚ_[p] R]
    [IsScalarTower ℤ_[p] ℚ_[p] R] (γ : R →+* ℂ_[p])
    (hγ : ∀ z : ℤ_[p],
      γ (algebraMap ℤ_[p] R z) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] z)) :
    R →ₐ[ℚ_[p]] ℂ_[p] where
  toRingHom := γ
  commutes' q := by
    have h : γ.comp (algebraMap ℚ_[p] R) = algebraMap ℚ_[p] ℂ_[p] :=
      IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) <| RingHom.ext fun z ↦ by
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hγ z]
    exact DFunLike.congr_fun h q

@[simp]
theorem algHomOfPadicInt_apply {R : Type*} [Ring R] [Algebra ℤ_[p] R] [Algebra ℚ_[p] R]
    [IsScalarTower ℤ_[p] ℚ_[p] R] (γ : R →+* ℂ_[p])
    (hγ : ∀ z : ℤ_[p],
      γ (algebraMap ℤ_[p] R z) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] z))
    (r : R) :
    algHomOfPadicInt γ hγ r = γ r := by
  rfl

@[simp]
theorem toRingHom_algHomOfPadicInt {R : Type*} [Ring R] [Algebra ℤ_[p] R] [Algebra ℚ_[p] R]
    [IsScalarTower ℤ_[p] ℚ_[p] R] (γ : R →+* ℂ_[p])
    (hγ : ∀ z : ℤ_[p],
      γ (algebraMap ℤ_[p] R z) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] z)) :
    (algHomOfPadicInt γ hγ : R →+* ℂ_[p]) = γ := by
  rfl

/-- Every `ℚ_p`-algebra homomorphism `PadicAlgCl p →ₐ[ℚ_p] ℂ_p` factors uniquely through the
inclusion `PadicAlgCl p → ℂ_p` via an automorphism in `Gal(PadicAlgCl p / ℚ_p)`. -/
noncomputable def algHomEquivGal :
    (PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) ≃ (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  let lift (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p :=
    { toFun := fun x ↦ (mem_range_coe_algHom γ x).choose
      map_one' := UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        rw [(mem_range_coe_algHom γ 1).choose_spec, map_one, PadicComplex.coe_eq, map_one]
      map_mul' := fun x y ↦ UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        rw [(mem_range_coe_algHom γ (x * y)).choose_spec, map_mul, PadicComplex.coe_eq, map_mul,
          ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, (mem_range_coe_algHom γ x).choose_spec,
          (mem_range_coe_algHom γ y).choose_spec]
      map_zero' := UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        rw [(mem_range_coe_algHom γ 0).choose_spec, map_zero, PadicComplex.coe_eq, map_zero]
      map_add' := fun x y ↦ UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        rw [(mem_range_coe_algHom γ (x + y)).choose_spec, map_add, PadicComplex.coe_eq, map_add,
          ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, (mem_range_coe_algHom γ x).choose_spec,
          (mem_range_coe_algHom γ y).choose_spec]
      commutes' := fun q ↦ UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        rw [(mem_range_coe_algHom γ (algebraMap ℚ_[p] (PadicAlgCl p) q)).choose_spec,
          AlgHom.commutes, PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply] }
  have hlift (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) (x : PadicAlgCl p) :
      ((lift γ x : PadicAlgCl p) : ℂ_[p]) = γ x :=
    (mem_range_coe_algHom γ x).choose_spec
  let e := Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ_[p] (PadicAlgCl p)
  have he (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) (x : PadicAlgCl p) :
      ((e.symm (lift γ) x : PadicAlgCl p) : ℂ_[p]) = γ x := by
    have h1 : (e.symm (lift γ)) x = lift γ x := by
      have h2 := AlgHom.congr_fun (e.apply_symm_apply (lift γ)) x
      simpa only [e, Algebra.IsAlgebraic.algEquivEquivAlgHom_apply, AlgEquiv.coe_toAlgHom] using h2
    rw [h1]
    exact hlift γ x
  { toFun := fun γ ↦ e.symm (lift γ)
    invFun := fun σ ↦ (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ.toAlgHom
    left_inv := fun γ ↦ AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
        ← PadicComplex.coe_eq, he]
    right_inv := fun σ ↦ AlgEquiv.ext fun x ↦
      UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
        simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
          ← PadicComplex.coe_eq] using
          he ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ.toAlgHom) x }

@[simp]
theorem algHomEquivGal_symm_apply (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    algHomEquivGal.symm σ x = (σ x : ℂ_[p]) :=
  (PadicComplex.coe_eq (p := p) (σ x)).symm

@[simp]
theorem coe_algHomEquivGal_apply (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) (x : PadicAlgCl p) :
    ((algHomEquivGal γ x : PadicAlgCl p) : ℂ_[p]) = γ x := by
  have h := AlgHom.congr_fun (algHomEquivGal.symm_apply_apply γ) x
  rwa [algHomEquivGal_symm_apply] at h

end PadicComplex
