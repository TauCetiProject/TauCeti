/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.InvariantsAction

/-!
# Elements of a Hecke ring as functions on the group

Let `Δ` be a submonoid of a group `G` and `H₁`, `H₂` subgroups. An element `f = ∑_D f(D) [D]` of
`HeckeCosetModule Δ H₁ H₂ R` gives the function `∑_D f(D) 1_D` on `G`
(`HeckeCosetModule.toFunction`), which takes the value `f(D)` on each double coset `D`. This is the
function through which the Hecke ring acts by Hecke operators
(`HeckeCosetModule.coe_invariantsActionLinearMap_eq_heckeOperator`). This file defines it as a
linear map in `f` and proves that this map is injective, sends `a [D]` to the indicator of `D`
scaled by `a`, and gives functions invariant under `H₁` on the left and `H₂` on the right
(`HeckeCosetModule.toFunction_mul_mul`), so constant on the cosets of `H₂`
(`HeckeCosetModule.toFunction_eq_of_mk_eq`), which vanish outside `Δ` when `H₁` and `H₂` lie in
`Δ` (`HeckeCosetModule.mem_of_toFunction_ne_zero`). Its values are the lemmas
`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_mem` and
`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_notMem` about the sum `∑_D f(D) 1_D`, after
`HeckeCosetModule.toFunction_apply`.

## Main definitions

* `HeckeCosetModule.toFunction`: the linear map sending `f` to the function `∑_D f(D) 1_D` on `G`.
* `HeckeCosetModule.invariantsSubmodule`: the invariant vectors in a stable subspace of a
  representation, as a submodule for the Hecke ring.

## Main results

* `HeckeCosetModule.toFunction_coe`: the value at `g ∈ Δ` is the coefficient of its double coset.
* `HeckeCosetModule.toFunction_single`, `HeckeCosetModule.toFunction_injective`: the function of a
  basis element, and injectivity.
* `HeckeCosetModule.exists_mem_toSet_of_toFunction_ne_zero`: where it is not zero.
* `HeckeCosetModule.mem_of_toFunction_ne_zero`: the function vanishes outside `Δ` when `H₁` and
  `H₂` lie in `Δ`.
* `HeckeCosetModule.toFunction_mul_mul`, `HeckeCosetModule.toFunction_mul_right`: invariance
  under `H₁` on the left and `H₂` on the right; `HeckeCosetModule.toFunction_eq_of_mk_eq`: the
  value at `g` depends only on the coset `g H₂`.
* `HeckeCosetModule.coe_invariantsActionLinearMap_eq_heckeOperator`: the action on invariants is the
  Hecke operator of `toFunction f`, also at mixed levels; it preserves stable submodules
  (`HeckeCosetModule.coe_invariantsActionLinearMap_mem`).
* `HeckeCosetModule.coe_smul_invariants_coind_apply`: the action of the Hecke ring on the
  invariants of a coinduced representation, as a sum over cosets.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.heckeCosetFn`, the coset function of an
  element of the group ring); Apache 2.0, Copyright 2026 Anthropic, PBC, descended from
  https://github.com/lsernau/grh-lean.
-/

public section

open DoubleCoset Representation
open scoped HeckeCosetModule

namespace HeckeCosetModule

section Semiring

variable {G R : Type*} [Group G] [Semiring R] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- The function `∑_D f(D) 1_D` on `G` of an element `f` of the Hecke coset module, as a linear map
in `f`. -/
noncomputable def toFunction : HeckeCosetModule Δ H₁ H₂ R →ₗ[R] G → R :=
  Finsupp.linearCombination R fun D : HeckeCoset Δ H₁ H₂ ↦
    (doubleCoset (D.rep : G) H₁ H₂).indicator 1

/-- The value of `HeckeCosetModule.toFunction f` at `g`, as a sum over the support of `f`. -/
theorem toFunction_apply (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) :
    toFunction f g = ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 g := by
  refine (congrFun (Finsupp.linearCombination_apply R f) g).trans ?_
  simp only [HeckeCosetModule.sum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The function of `a [D]` is `a` times the indicator of `D`. -/
@[simp]
theorem toFunction_single (D : HeckeCoset Δ H₁ H₂) (a : R) :
    toFunction (single R D a) = D.toSet.indicator fun _ ↦ a := by
  classical
  ext g
  rw [toFunction_apply, ← sum_def (single R D a) fun D' b ↦
      b * (doubleCoset (D'.rep : G) H₁ H₂).indicator 1 g,
    sum_single_index _ (MulZeroClass.zero_mul _), HeckeCoset.toSet_eq_doubleCoset_rep]
  simp [Set.indicator_apply]

/-- The value of `toFunction f` at `g ∈ Δ` is the coefficient of the double coset of `g`. -/
@[simp]
theorem toFunction_coe (f : HeckeCosetModule Δ H₁ H₂ R) (g : Δ) :
    toFunction f (g : G) = f (HeckeCoset.mk H₁ H₂ g) := by
  rw [toFunction_apply,
    sum_mul_indicator_doubleCoset_apply_of_mem f (HeckeCoset.mem_doubleCoset_rep_mk g)]

/-- An element of the Hecke coset module is determined by its function. -/
theorem toFunction_injective :
    Function.Injective (toFunction : HeckeCosetModule Δ H₁ H₂ R → G → R) := fun f f' h ↦
  DFunLike.ext f f' fun D ↦ by
    have hD := mem_doubleCoset_self H₁ H₂ (D.rep : G)
    rw [← sum_mul_indicator_doubleCoset_apply_of_mem f hD,
      ← sum_mul_indicator_doubleCoset_apply_of_mem f' hD, ← toFunction_apply, ← toFunction_apply, h]

/-- If `toFunction f` does not vanish at `g`, then `g` lies in a double coset where `f` is not
zero. -/
theorem exists_mem_toSet_of_toFunction_ne_zero {f : HeckeCosetModule Δ H₁ H₂ R} {g : G}
    (hg : toFunction f g ≠ 0) : ∃ D : HeckeCoset Δ H₁ H₂, f D ≠ 0 ∧ g ∈ D.toSet := by
  rw [toFunction_apply] at hg
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  refine ⟨D, left_ne_zero_of_mul hD, ?_⟩
  rw [HeckeCoset.toSet_eq_doubleCoset_rep]
  exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hD)

/-- If `H₁` and `H₂` lie in `Δ`, then `toFunction f` vanishes outside `Δ`. -/
theorem mem_of_toFunction_ne_zero (h₁ : H₁.toSubmonoid ≤ Δ) (h₂ : H₂.toSubmonoid ≤ Δ)
    {f : HeckeCosetModule Δ H₁ H₂ R} {g : G} (hg : toFunction f g ≠ 0) : g ∈ Δ := by
  obtain ⟨D, -, hD⟩ := exists_mem_toSet_of_toFunction_ne_zero hg
  rw [HeckeCoset.toSet_eq_doubleCoset_rep] at hD
  exact Submonoid.mem_of_mem_doubleCoset h₁ h₂ D.rep.property hD

/-- `toFunction f` is left invariant under `H₁` and right invariant under `H₂`. -/
theorem toFunction_mul_mul (f : HeckeCosetModule Δ H₁ H₂ R) {l r : G} (hl : l ∈ H₁) (hr : r ∈ H₂)
    (g : G) : toFunction f (l * g * r) = toFunction f g := by
  simpa only [toFunction_apply] using sum_mul_indicator_doubleCoset_apply_mul_mul f hl hr g

/-- `toFunction f` is right invariant under `H₂`. -/
theorem toFunction_mul_right (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) {r : G} (hr : r ∈ H₂) :
    toFunction f (g * r) = toFunction f g := by
  simpa using toFunction_mul_mul f (one_mem H₁) hr g

/-- `toFunction f` is constant on the cosets of `H₂`. -/
theorem toFunction_eq_of_mk_eq (f : HeckeCosetModule Δ H₁ H₂ R) {g g' : G}
    (h : (g : G ⧸ H₂) = g') : toFunction f g = toFunction f g' := by
  rw [← toFunction_mul_right f g (QuotientGroup.eq.1 h), mul_inv_cancel_left]

/-- The function of an element of the Hecke coset module is supported on finitely many cosets of
`H₂`. -/
theorem finite_support_toFunction_on_quotient [IsHeckeTriple Δ H₁ H₂]
    (f : HeckeCosetModule Δ H₁ H₂ R) :
    (Function.support fun q : G ⧸ H₂ ↦ toFunction f q.out).Finite := by
  simpa only [← toFunction_apply] using
    finite_support_sum_mul_indicator_doubleCoset_on_quotient f fun _ _ ↦ inferInstance

end Semiring

section Invariants

variable {G R V : Type*} [Group G] [CommRing R] [AddCommGroup V] [Module R V] {Δ : Submonoid G}
  {H₁ H₂ : Subgroup G}

/-- An element `f` of the Hecke coset module acts from the `H₂`-invariants to the `H₁`-invariants of
a representation by the Hecke operator of its function `toFunction f`. -/
theorem coe_invariantsActionLinearMap_eq_heckeOperator [IsHeckeTriple Δ H₁ H₂]
    (ρ : Representation R G V) (f : HeckeCosetModule Δ H₁ H₂ R)
    (v : invariants (ρ.comp H₂.subtype)) :
    (invariantsActionLinearMap ρ f v : V) = ρ.heckeOperator H₂ (toFunction f) v := by
  rw [coe_invariantsActionLinearMap_apply]
  exact congrArg (ρ.heckeOperator H₂ · (v : V)) (funext fun g ↦ (toFunction_apply f g).symm)

/-- **The Hecke coset module preserves stable submodules**: if `H₁ ≤ Δ` and `W` is stable under
`ρ(g)` for `g ∈ Δ`, then every element of `HeckeCosetModule Δ H₁ H₂ R` maps the `H₂`-invariant
vectors in `W` into `W`. -/
theorem coe_invariantsActionLinearMap_mem (h₁ : H₁.toSubmonoid ≤ Δ) {ρ : Representation R G V}
    {W : Submodule R V} (hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W) (f : HeckeCosetModule Δ H₁ H₂ R)
    {v : invariants (ρ.comp H₂.subtype)} (hv : (v : V) ∈ W) :
    (invariantsActionLinearMap ρ f v : V) ∈ W := by
  rw [invariantsActionLinearMap_apply, sum_def, LinearMap.sum_apply, Submodule.coe_sum]
  refine W.sum_mem fun D _ ↦ W.smul_mem _ ?_
  rcases finite_or_infinite (DecompQuotient H₁ H₂ (D.rep : G)) with h | h
  · have := Fintype.ofFinite (DecompQuotient H₁ H₂ (D.rep : G))
    rw [HeckeCoset.invariantsHecke_apply]
    exact W.sum_mem fun i _ ↦ hW _ (Δ.mul_mem (h₁ i.out.property) D.rep.property) _ hv
  · simp [HeckeCoset.invariantsHecke_eq_zero_of_infinite]

/-- **The Hecke module of a stable subspace.** Let `W` be a subspace of a representation `ρ` of `G`
which is stable under `ρ(g)` for `g ∈ Δ`. The `H`-invariant vectors in `W` form a submodule for the
Hecke ring `𝕋 Δ H R`. -/
noncomputable def invariantsSubmodule (ρ : Representation R G V) (H : Subgroup G)
    [IsHeckeTriple Δ H H] (W : Submodule R V) (hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W) :
    Submodule (𝕋 Δ H R) (invariants (ρ.comp H.subtype)) where
  toAddSubmonoid := (W.comap (invariants (ρ.comp H.subtype)).subtype).toAddSubmonoid
  smul_mem' f _ hv := by
    rw [smul_invariants_def, ← AlgHom.toLinearMap_apply, toLinearMap_invariantsAction]
    exact coe_invariantsActionLinearMap_mem (IsHeckeTriple.left_le H) hW f hv

@[simp]
theorem mem_invariantsSubmodule {ρ : Representation R G V} {H : Subgroup G} [IsHeckeTriple Δ H H]
    {W : Submodule R V} {hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W}
    {v : invariants (ρ.comp H.subtype)} : v ∈ invariantsSubmodule ρ H W hW ↔ (v : V) ∈ W :=
  Iff.rfl

end Invariants

/-- **The Hecke ring on the invariants of a coinduced representation**: `f` acts on an `H`-invariant
equivariant function `ψ` by `(f • ψ)(x) = ∑_{g H} f(g) ψ(x g)`. -/
theorem coe_smul_invariants_coind_apply {A G Γ W : Type*} [CommRing A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W} {Δ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H A)
    (ψ : invariants ((coind e ρ).comp H.subtype)) (x : G) :
    ((f • ψ : invariants ((coind e ρ).comp H.subtype)) : coindV e ρ).val x =
      ∑ᶠ q : G ⧸ H, toFunction f q.out • (ψ : coindV e ρ).val (x * q.out) := by
  have h_fin := finite_support_toFunction_on_quotient f
  -- evaluation of an endomorphism of `coindV e ρ` at `ψ` and then at `x`
  let L : Module.End A (coindV e ρ) →ₗ[A] W :=
    LinearMap.proj x ∘ₗ (coindV e ρ).subtype ∘ₗ LinearMap.applyₗ (ψ : coindV e ρ)
  have hL (T : Module.End A (coindV e ρ)) : L T = (T ψ).val x := rfl
  simp only [smul_invariants_def, coe_invariantsAction_apply, ← toFunction_apply,
    heckeOperator_def]
  rw [← hL, map_finsum _ (h_fin.subset fun q hq ↦ left_ne_zero_of_smul hq)]
  simp [hL, coe_coind_apply]

end HeckeCosetModule
