/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Submodules invariant under a monoid action

Let `Γ` act on an `R`-module `M` by `R`-linear maps, that is by a `DistribSMul Γ M` commuting with
the scalars, typically a `DistribMulAction` of a monoid. A submodule `V` is **`Γ`-invariant** when
`γ • x ∈ V` for every `γ : Γ` and `x ∈ V`. This file provides three constructions around that
condition.

* The **invariant core** `V.invariantCore Γ = ⨅ γ, V.comap (γ • ·)` of a submodule `V`: the set
  of `x` with `γ • x ∈ V` for every `γ`, the largest submodule that every `γ` maps into `V`. It is
  monotone in `V`, and when `Γ` is a monoid it is the largest `Γ`-invariant submodule contained in
  `V`, in the same way as `Subgroup.normalCore` is the largest normal subgroup contained in a
  subgroup.
* The **induced action on the quotient** by a `Γ`-invariant submodule `V`, for a monoid `Γ`: each
  `γ` descends to an `R`-linear endomorphism of `M ⧸ V`, and together they form a monoid
  homomorphism `Submodule.quotientToModuleEnd hV : Γ →* Module.End R (M ⧸ V)`. It is Mathlib's
  quotient representation `Representation.quotient` of `DistribMulAction.toModuleEnd`, taking the
  invariance of `V` elementwise. Its kernel consists of the `γ` with `γ • x - x ∈ V` for all `x`,
  it grows with `V`, and the action is compatible with the factor maps `M ⧸ V → M ⧸ V'`.
* The **restriction of a group action by linear equivalences** `ρ : G →* (V ≃ₗ[K] V)` to a
  `G`-invariant `S`-submodule `P : Submodule S V` (with compatible scalar actions of `S` and `K`),
  yielding `P.restrictLinearEquivHom ρ hP : G →* (P ≃ₗ[S] P)`.

For a compact monoid acting continuously on a topological module the invariant cores of the open
submodules are open. If the module is linearly topologized, the invariant open submodules therefore
form a basis of neighbourhoods of zero; that is where the invariant core is used.

## Main definitions

* `Submodule.invariantCore`: the largest submodule that every element of `Γ` maps into a given one.
* `Submodule.quotientToModuleEnd`: the action of `Γ` on the quotient by an invariant submodule.
* `Submodule.restrictLinearEquivHom`: restriction of a group homomorphism `G →* (V ≃ₗ[K] V)` to
  an invariant `S`-submodule `P`.

## Main results

* `Submodule.mem_invariantCore`, `Submodule.le_invariantCore_iff`, `Submodule.invariantCore_mono`,
  `Submodule.invariantCore_le`, `Submodule.smul_mem_invariantCore`,
  `Submodule.invariantCore_eq_self_iff`: the characteristic properties of the invariant core.
* `Submodule.quotientToModuleEnd_mk`, `Submodule.mem_mker_quotientToModuleEnd`,
  `Submodule.mker_quotientToModuleEnd_mono`, `Submodule.factor_quotientToModuleEnd`: the
  induced action on classes, its kernel, and its compatibility with the factor maps.
* `Submodule.coe_restrictLinearEquivHom_apply`, `Submodule.coe_restrictLinearEquivHom_symm_apply`:
  evaluation of the restricted linear-equivalence action and its inverse on ambient elements.
-/

public section

namespace Submodule

section DistribSMul

variable {Γ R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DistribSMul Γ M]
  [SMulCommClass Γ R M]

variable (Γ) in
/-- The **invariant core** of a submodule `V` under the action of `Γ`: the elements `x` with
`γ • x ∈ V` for every `γ : Γ`. It is the largest submodule that every `γ` maps into `V`
(`Submodule.le_invariantCore_iff`); for a monoid action it is the largest `Γ`-invariant submodule
contained in `V` (`Submodule.invariantCore_le`, `Submodule.smul_mem_invariantCore`). -/
def invariantCore (V : Submodule R M) : Submodule R M :=
  ⨅ γ : Γ, V.comap (DistribSMul.toLinearMap R M γ)

/-- An element belongs to the invariant core exactly when its entire orbit lies in `V`. -/
@[simp]
theorem mem_invariantCore {V : Submodule R M} {x : M} :
    x ∈ V.invariantCore Γ ↔ ∀ γ : Γ, γ • x ∈ V := by
  simp [invariantCore, mem_iInf, mem_comap]

/-- A submodule lies in the invariant core of `V` exactly when every translate lies in `V`. -/
theorem le_invariantCore_iff {V W : Submodule R M} :
    W ≤ V.invariantCore Γ ↔ ∀ γ : Γ, ∀ x ∈ W, γ • x ∈ V :=
  ⟨fun h γ _ hx => mem_invariantCore.1 (h hx) γ,
    fun h _ hx => mem_invariantCore.2 fun γ => h γ _ hx⟩

/-- Taking invariant cores preserves inclusions of submodules. -/
theorem invariantCore_mono : Monotone (invariantCore Γ : Submodule R M → Submodule R M) :=
  fun _ _ h => le_invariantCore_iff.2 fun γ _ hx => h (mem_invariantCore.1 hx γ)

end DistribSMul

section Monoid

variable {Γ R M : Type*} [Monoid Γ] [Semiring R] [AddCommMonoid M] [Module R M]
  [DistribMulAction Γ M] [SMulCommClass Γ R M]

variable (Γ) in
/-- The invariant core is contained in the original submodule. -/
theorem invariantCore_le (V : Submodule R M) : V.invariantCore Γ ≤ V := fun x hx => by
  simpa using mem_invariantCore.1 hx 1

/-- The invariant core is preserved by the action of `Γ`. -/
theorem smul_mem_invariantCore {V : Submodule R M} (γ : Γ) {x : M} (hx : x ∈ V.invariantCore Γ) :
    γ • x ∈ V.invariantCore Γ :=
  mem_invariantCore.2 fun δ => smul_smul δ γ x ▸ mem_invariantCore.1 hx (δ * γ)

/-- A submodule equals its invariant core exactly when it is preserved by the action. -/
theorem invariantCore_eq_self_iff {V : Submodule R M} :
    V.invariantCore Γ = V ↔ ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V :=
  (invariantCore_le Γ V).ge_iff_eq.symm.trans le_invariantCore_iff

end Monoid

section Quotient

variable {Γ R M : Type*} [Monoid Γ] [Ring R] [AddCommGroup M] [Module R M]
  [DistribMulAction Γ M] [SMulCommClass Γ R M] {V V' : Submodule R M}

/-- The action of `Γ` on the quotient `M ⧸ V` by a `Γ`-invariant submodule `V`, as a monoid
homomorphism into the `R`-linear endomorphisms of the quotient: `γ` sends the class of `x` to the
class of `γ • x` (`Submodule.quotientToModuleEnd_mk`). It is the quotient representation
`Representation.quotient` of `DistribMulAction.toModuleEnd`, with the invariance of `V` stated
elementwise. -/
def quotientToModuleEnd (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) : Γ →* Module.End R (M ⧸ V) :=
  Representation.quotient (DistribMulAction.toModuleEnd R M) V fun γ x hx => by
    simpa using hV γ x hx

/-- The induced action sends the class of `x` to the class of `γ • x`. -/
@[simp]
theorem quotientToModuleEnd_mk (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) (γ : Γ) (x : M) :
    quotientToModuleEnd hV γ (Quotient.mk x) = Quotient.mk (γ • x) :=
  (rfl)

/-- An element acts trivially on the quotient exactly when it moves every `x` by an element
of `V`. The kernel is a submonoid, so no inverses in `Γ` are needed. -/
theorem mem_mker_quotientToModuleEnd (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) {γ : Γ} :
    γ ∈ MonoidHom.mker (quotientToModuleEnd hV) ↔ ∀ x : M, γ • x - x ∈ V := by
  simp only [MonoidHom.mem_mker, ← Submodule.Quotient.eq, LinearMap.ext_iff,
    Submodule.Quotient.forall, quotientToModuleEnd_mk, one_apply_eq_self]

/-- The kernel of the induced action grows with the submodule. -/
theorem mker_quotientToModuleEnd_mono (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V)
    (hV' : ∀ γ : Γ, ∀ x ∈ V', γ • x ∈ V') (h : V ≤ V') :
    MonoidHom.mker (quotientToModuleEnd hV) ≤ MonoidHom.mker (quotientToModuleEnd hV') :=
  fun _ hγ => (mem_mker_quotientToModuleEnd hV').2 fun x =>
    h ((mem_mker_quotientToModuleEnd hV).1 hγ x)

/-- The induced actions on `M ⧸ V` and `M ⧸ V'`, for invariant `V ≤ V'`, are compatible with
the factor map `M ⧸ V → M ⧸ V'`. -/
theorem factor_quotientToModuleEnd (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V)
    (hV' : ∀ γ : Γ, ∀ x ∈ V', γ • x ∈ V') (h : V ≤ V') (γ : Γ) (y : M ⧸ V) :
    factor h (quotientToModuleEnd hV γ y) = quotientToModuleEnd hV' γ (factor h y) := by
  induction y using Quotient.induction_on with | _ x => simp

end Quotient

section RestrictLinearEquiv

variable {G S K V : Type*} [Group G] [Semiring S] [Semiring K] [AddCommMonoid V]
  [Module S V] [Module K V] [LinearMap.CompatibleSMul V V S K]

/-- Restrict a group homomorphism `ρ : G →* (V ≃ₗ[K] V)` to an invariant `S`-submodule `P`,
yielding a group homomorphism `G →* (P ≃ₗ[S] P)`. -/
def restrictLinearEquivHom (P : Submodule S V) (ρ : G →* (V ≃ₗ[K] V))
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) : G →* (P ≃ₗ[S] P) where
  toFun g := LinearEquiv.ofLinearMap
    (((ρ g).toLinearMap.restrictScalars S).restrict fun x hx ↦ by simpa using hP g x hx)
    (((ρ g⁻¹).toLinearMap.restrictScalars S).restrict fun x hx ↦ by simpa using hP g⁻¹ x hx)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.restrict_apply,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.restrict_apply,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
  map_one' := LinearEquiv.ext fun x ↦ Subtype.ext <| by
    simp [LinearEquiv.coe_ofLinearMap]
  map_mul' u v := LinearEquiv.ext fun x ↦ Subtype.ext <| by
    simp [LinearEquiv.coe_ofLinearMap, mul_apply_eq_comp]

/-- The restricted automorphism acts on elements of `P` by the ambient automorphism `ρ g`. -/
@[simp]
theorem coe_restrictLinearEquivHom_apply (P : Submodule S V) (ρ : G →* (V ≃ₗ[K] V))
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) (g : G) (x : P) :
    (P.restrictLinearEquivHom ρ hP g x : V) = ρ g x := (rfl)

/-- The inverse of the restricted automorphism acts on elements of `P` by `ρ g⁻¹`. -/
@[simp]
theorem coe_restrictLinearEquivHom_symm_apply (P : Submodule S V) (ρ : G →* (V ≃ₗ[K] V))
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) (g : G) (x : P) :
    ((P.restrictLinearEquivHom ρ hP g).symm x : V) = ρ g⁻¹ x := (rfl)

end RestrictLinearEquiv

end Submodule

namespace Submodule

open scoped Pointwise

variable {R V G : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [Group G] [DistribMulAction G V] [SMulCommClass G R V]
  {P : Subgroup G} {g : G} {D M : Submodule R V}

/-- An element that preserves two submodules preserves their sum. -/
theorem mem_stabilizer_sup (hd : g ∈ MulAction.stabilizer G D)
    (hm : g ∈ MulAction.stabilizer G M) : g ∈ MulAction.stabilizer G (D ⊔ M) := by
  rw [MulAction.mem_stabilizer_iff, Submodule.smul_sup',
    MulAction.mem_stabilizer_iff.mp hd, MulAction.mem_stabilizer_iff.mp hm]

/-- If an element normalizes the acting subgroup and stabilizes a submodule,
it stabilizes the invariant core of that submodule. -/
theorem mem_stabilizer_invariantCore (hn : g ∈ Subgroup.normalizer (P : Set G))
    (hg : g ∈ MulAction.stabilizer G M) :
    g ∈ MulAction.stabilizer G (M.invariantCore P) := by
  have h (a : G) (ha : a ∈ Subgroup.normalizer (P : Set G))
      (hm : a ∈ MulAction.stabilizer G M) : a • M.invariantCore P ≤ M.invariantCore P := by
    rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap]
    intro x hx
    apply Submodule.mem_comap.mpr
    refine Submodule.mem_invariantCore.mpr fun p ↦ ?_
    have hp := (Subgroup.mem_normalizer_iff''.mp ha p.val).mp p.property
    have ht := Submodule.mem_invariantCore.mp hx (⟨_, hp⟩ : P)
    have hu := (mem_stabilizer_iff_smul_le.mp hm).1 (smul_mem_pointwise_smul _ a _ ht)
    change a • ((a⁻¹ * p.val * a) • x) ∈ M at hu
    simpa only [Subgroup.smul_def, DistribSMul.toLinearMap_apply, mul_smul, smul_inv_smul] using hu
  exact mem_stabilizer_iff_smul_le.mpr ⟨h g hn hg, h _ (inv_mem hn) (inv_mem hg)⟩

end Submodule
