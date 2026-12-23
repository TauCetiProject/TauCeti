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
(`HeckeCosetModule.coe_invariantsAction_apply`). This file names it and proves that it is additive,
homogeneous and injective, with the indicator of `D` scaled by `a` as the function of `a [D]`. Its
values and invariance are the lemmas `HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_mem`,
`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_notMem` and
`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_mul_mul` about the sum `∑_D f(D) 1_D`, after
`HeckeCosetModule.toFunction_apply`.

## Main definitions

* `HeckeCosetModule.toFunction f`: the function `∑_D f(D) 1_D` on `G`.

## Main results

* `HeckeCosetModule.toFunction_add`, `HeckeCosetModule.toFunction_smul`,
  `HeckeCosetModule.toFunction_single`, `HeckeCosetModule.toFunction_injective`: the function of a
  sum, of a multiple and of a basis element, and injectivity.
* `HeckeCosetModule.exists_mem_toSet_of_toFunction_ne_zero`: where it is not zero.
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

/-- `f.toFunction` vanishes at a point that lies in no double coset of `Δ`. -/
theorem toFunction_eq_zero_of_forall_notMem (f : HeckeCosetModule Δ H₁ H₂ R) {g : G}
    (hg : ∀ D : HeckeCoset Δ H₁ H₂, g ∉ D.toSet) : f.toFunction g = 0 :=
  (toFunction_apply f g).trans <| Finset.sum_eq_zero fun D _ ↦ by
    rw [Set.indicator_of_notMem (HeckeCoset.toSet_eq_doubleCoset_rep D ▸ hg D),
      MulZeroClass.mul_zero]

/-- At each point `g`, either every `f.toFunction g` is the coefficient of one double coset, or
every `f.toFunction g` is zero. -/
private theorem toFunction_apply_eq_or (g : G) :
    (∃ D : HeckeCoset Δ H₁ H₂, g ∈ D.toSet ∧
      ∀ f : HeckeCosetModule Δ H₁ H₂ R, f.toFunction g = f D) ∨
      ((∀ D : HeckeCoset Δ H₁ H₂, g ∉ D.toSet) ∧
        ∀ f : HeckeCosetModule Δ H₁ H₂ R, f.toFunction g = 0) := by
  by_cases h : ∃ D : HeckeCoset Δ H₁ H₂, g ∈ D.toSet
  · obtain ⟨D, hD⟩ := h
    refine Or.inl ⟨D, hD, fun f ↦ (toFunction_apply f g).trans ?_⟩
    exact sum_mul_indicator_doubleCoset_apply_of_mem f (HeckeCoset.toSet_eq_doubleCoset_rep D ▸ hD)
  · have h' (D : HeckeCoset Δ H₁ H₂) : g ∉ D.toSet := fun hD ↦ h ⟨D, hD⟩
    exact Or.inr ⟨h', fun f ↦ toFunction_eq_zero_of_forall_notMem f h'⟩

/-- The function of `0` is `0`. -/
@[simp]
theorem toFunction_zero : (0 : HeckeCosetModule Δ H₁ H₂ R).toFunction = 0 := by
  ext g
  obtain ⟨D, -, h⟩ | ⟨-, h⟩ := toFunction_apply_eq_or (R := R) (H₁ := H₁) (H₂ := H₂) (Δ := Δ) g
  · rw [h, zero_apply, Pi.zero_apply]
  · rw [h, Pi.zero_apply]

/-- The function of a sum is the sum of the functions. -/
@[simp]
theorem toFunction_add (f f' : HeckeCosetModule Δ H₁ H₂ R) :
    (f + f').toFunction = f.toFunction + f'.toFunction := by
  ext g
  obtain ⟨D, -, h⟩ | ⟨-, h⟩ := toFunction_apply_eq_or (R := R) (H₁ := H₁) (H₂ := H₂) (Δ := Δ) g
  · rw [Pi.add_apply, h, h, h, add_apply]
  · rw [Pi.add_apply, h, h, h, add_zero]

/-- The function of `a • f` is `a` times the function of `f`. -/
@[simp]
theorem toFunction_smul (a : R) (f : HeckeCosetModule Δ H₁ H₂ R) :
    (a • f).toFunction = a • f.toFunction := by
  ext g
  obtain ⟨D, -, h⟩ | ⟨-, h⟩ := toFunction_apply_eq_or (R := R) (H₁ := H₁) (H₂ := H₂) (Δ := Δ) g
  · rw [Pi.smul_apply, h, h, smul_apply, smul_eq_mul]
  · rw [Pi.smul_apply, h, h, smul_zero]

/-- The function of `a [D]` is `a` times the indicator of `D`. -/
@[simp]
theorem toFunction_single (D : HeckeCoset Δ H₁ H₂) (a : R) :
    (single R D a).toFunction = D.toSet.indicator fun _ ↦ a := by
  classical
  ext g
  obtain ⟨D', hD', h⟩ | ⟨hg, h⟩ := toFunction_apply_eq_or (R := R) (H₁ := H₁) (H₂ := H₂) (Δ := Δ) g
  · rw [h, single_apply]
    by_cases hD : D = D'
    · rw [ite_eq_left hD, Set.indicator_of_mem (hD ▸ hD')]
    · refine (ite_eq_right hD).trans (Set.indicator_of_notMem (fun hg ↦ hD ?_) _).symm
      rw [HeckeCoset.toSet_eq_doubleCoset_rep] at hg hD'
      exact HeckeCoset.eq_of_mem_doubleCoset_rep hg hD'
  · rw [h, Set.indicator_of_notMem (hg D)]

/-- An element of the Hecke coset module is determined by its function. -/
theorem toFunction_injective :
    Function.Injective (toFunction : HeckeCosetModule Δ H₁ H₂ R → G → R) := fun f f' h ↦
  DFunLike.ext f f' fun D ↦ by
    have hD := mem_doubleCoset_self H₁ H₂ (D.rep : G)
    rw [← sum_mul_indicator_doubleCoset_apply_of_mem f hD,
      ← sum_mul_indicator_doubleCoset_apply_of_mem f' hD, ← toFunction_apply, ← toFunction_apply, h]

/-- If `f.toFunction` does not vanish at `g`, then `g` lies in a double coset where `f` is not
zero. -/
theorem exists_mem_toSet_of_toFunction_ne_zero {f : HeckeCosetModule Δ H₁ H₂ R} {g : G}
    (hg : f.toFunction g ≠ 0) : ∃ D : HeckeCoset Δ H₁ H₂, f D ≠ 0 ∧ g ∈ D.toSet := by
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  refine ⟨D, left_ne_zero_of_mul hD, ?_⟩
  rw [HeckeCoset.toSet_eq_doubleCoset_rep]
  exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hD)

/-- `f.toFunction` is right invariant under `H₂`. -/
theorem toFunction_mul_right (f : HeckeCosetModule Δ H₁ H₂ R) (g : G) {r : G} (hr : r ∈ H₂) :
    f.toFunction (g * r) = f.toFunction g := by
  simpa [toFunction_apply] using sum_mul_indicator_doubleCoset_apply_mul_mul f (one_mem H₁) hr g

end Semiring

/-- **The Hecke ring on the invariants of a coinduced representation**: `f` acts on an `H`-invariant
equivariant function `ψ` by `(f • ψ)(x) = ∑_{g H} f(g) ψ(x g)`. -/
theorem coe_smul_invariants_coind_apply {A G Γ W : Type*} [CommRing A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W} {Δ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H A)
    (ψ : invariants ((coind e ρ).comp H.subtype)) (x : G) :
    ((f • ψ : invariants ((coind e ρ).comp H.subtype)) : coindV e ρ).val x =
      ∑ᶠ q : G ⧸ H, f.toFunction q.out • (ψ : coindV e ρ).val (x * q.out) := by
  have h_fin : (Function.support fun q : G ⧸ H ↦ f.toFunction q.out).Finite :=
    finite_support_sum_mul_indicator_doubleCoset_on_quotient f fun _ _ ↦ inferInstance
  -- evaluation of an endomorphism of `coindV e ρ` at `ψ` and then at `x`
  let L : Module.End A (coindV e ρ) →ₗ[A] W :=
    LinearMap.proj x ∘ₗ (coindV e ρ).subtype ∘ₗ LinearMap.applyₗ (ψ : coindV e ρ)
  have hL (T : Module.End A (coindV e ρ)) : L T = (T ψ).val x := rfl
  simp only [smul_invariants_def, coe_invariantsAction_apply, ← toFunction_apply,
    heckeOperator_def]
  rw [← hL, map_finsum _ (h_fin.subset fun q hq ↦ left_ne_zero_of_smul hq)]
  simp [hL, coe_coind_apply]

end HeckeCosetModule
