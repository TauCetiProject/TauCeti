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
(`HeckeCosetModule.coe_invariantsAction_apply`). This file names it and restates for it the lemmas
about the sum `∑_D f(D) 1_D`.

## Main definitions

* `HeckeCosetModule.toFunction f`: the function `∑_D f(D) 1_D` on `G`.

## Main results

* `HeckeCosetModule.toFunction_of_mem`, `HeckeCosetModule.toFunction_of_notMem`: its values.
* `HeckeCosetModule.exists_mem_toSet_of_toFunction_ne_zero`: where it is not zero.
* `HeckeCosetModule.toFunction_mul_mul`: invariance under `H₁` and `H₂`.
* `HeckeCosetModule.finite_support_toFunction_out`: finite support on `G ⧸ H` for a Hecke pair.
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

/-- The function `∑_D f(D) 1_D` on `G` of an element `f` of the Hecke coset module. -/
noncomputable def toFunction (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) : R :=
  ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 g

/-- The definition of `HeckeCosetModule.toFunction`. -/
theorem toFunction_apply (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) :
    f.toFunction g = ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 g :=
  (rfl)

/-- `f.toFunction` takes the value `f(D)` on the double coset `D`. -/
theorem toFunction_of_mem (f : HeckeCosetModule Δ H₁ H₂ R) {D : HeckeCoset Δ H₁ H₂} {g : G}
    (hg : g ∈ D.toSet) : f.toFunction g = f D :=
  sum_mul_indicator_doubleCoset_apply_of_mem f (by rwa [← HeckeCoset.toSet_eq_doubleCoset_rep])

/-- `f.toFunction` vanishes outside `Δ` when `H₁` and `H₂` lie in `Δ`. -/
theorem toFunction_of_notMem (h₁ : H₁.toSubmonoid ≤ Δ) (h₂ : H₂.toSubmonoid ≤ Δ)
    (f : HeckeCosetModule Δ H₁ H₂ R) {g : G} (hg : g ∉ Δ) : f.toFunction g = 0 :=
  sum_mul_indicator_doubleCoset_apply_of_notMem h₁ h₂ f hg

/-- If `f.toFunction` does not vanish at `g`, then `g` lies in a double coset where `f` is not
zero. -/
theorem exists_mem_toSet_of_toFunction_ne_zero {f : HeckeCosetModule Δ H₁ H₂ R} {g : G}
    (hg : f.toFunction g ≠ 0) : ∃ D : HeckeCoset Δ H₁ H₂, f D ≠ 0 ∧ g ∈ D.toSet := by
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  refine ⟨D, left_ne_zero_of_mul hD, ?_⟩
  rw [HeckeCoset.toSet_eq_doubleCoset_rep]
  exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hD)

/-- `f.toFunction` is invariant under `H₁` on the left and `H₂` on the right. -/
theorem toFunction_mul_mul (f : HeckeCosetModule Δ H₁ H₂ R) {l r : G} (hl : l ∈ H₁) (hr : r ∈ H₂)
    (g : G) : f.toFunction (l * g * r) = f.toFunction g :=
  sum_mul_indicator_doubleCoset_apply_mul_mul f hl hr g

/-- `f.toFunction` is right invariant under `H₂`. -/
theorem toFunction_mul_right (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) {r : G} (hr : r ∈ H₂) :
    f.toFunction (g * r) = f.toFunction g := by
  simpa using f.toFunction_mul_mul (one_mem H₁) hr g

/-- For a Hecke pair, `f.toFunction` is supported on finitely many left cosets of `H`. -/
theorem finite_support_toFunction_out {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    (Function.support fun q : G ⧸ H ↦ f.toFunction q.out).Finite :=
  finite_support_sum_mul_indicator_doubleCoset_on_quotient f fun _ _ ↦ inferInstance

end Semiring

/-- **The Hecke ring on the invariants of a coinduced representation**: `f` acts on an `H`-invariant
equivariant function `ψ` by `(f • ψ)(x) = ∑_{g H} f(g) ψ(x g)`. -/
theorem coe_smul_invariants_coind_apply {A G Γ W : Type*} [CommRing A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W} {Δ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H A)
    (ψ : invariants ((coind e ρ).comp H.subtype)) (x : G) :
    ((f • ψ : invariants ((coind e ρ).comp H.subtype)) : coindV e ρ).val x =
      ∑ᶠ q : G ⧸ H, f.toFunction q.out • (ψ : coindV e ρ).val (x * q.out) := by
  have h_fin := f.finite_support_toFunction_out
  rw [smul_invariants_def, coe_invariantsAction_apply, heckeOperator_def]
  change ((LinearMap.proj x ∘ₗ (coindV e ρ).subtype ∘ₗ LinearMap.applyₗ (ψ : coindV e ρ))
    (∑ᶠ q : G ⧸ H, f.toFunction q.out • coind e ρ q.out)) = _
  rw [map_finsum _ (h_fin.subset fun q hq ↦ left_ne_zero_of_smul hq)]
  rfl

end HeckeCosetModule
