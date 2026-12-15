/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Representation
import TauCeti.NumberTheory.HeckeRing.LinearExtension

/-!
# The action of a Hecke ring on invariant vectors

Let `(H, Δ)` be a Hecke pair in a group `G` (`IsHeckeTriple Δ H H`), `R` a commutative ring and
`ρ` a representation of `G` on an `R`-module `V`. Each double coset `D = H g H`, `g ∈ Δ`, is a
finite union `⊔ᵢ bᵢ H` of left cosets and acts on the `H`-invariants of `V` by
`v ↦ ∑ᵢ ρ(bᵢ) v` (`HeckeCoset.invariantsHecke`). Extending linearly gives the action of the Hecke
ring `𝕋 Δ H R`, the `R`-linear combinations of double cosets with the convolution product, on
the `H`-invariants: `f` acts by `v ↦ ∑_{g H} f(g) ρ(g) v`. It is an `R`-algebra homomorphism
`𝕋 Δ H R →ₐ[R] Module.End R (invariants (ρ.comp H.subtype))`
(`HeckeCosetModule.invariantsAction`): the identity double coset `H` acts as the identity
(`HeckeCoset.invariantsHecke_one`), and a product of double cosets acts as the composition of
their actions (`HeckeCoset.invariantsHecke_comp`).

## Main definitions

* `HeckeCosetModule.invariantsActionLinearMap`: the linear extension of the actions of the
  double cosets on the `H`-invariants of `ρ`.
* `HeckeCosetModule.invariantsAction`: the same map as an `R`-algebra homomorphism.

## Main results

* `HeckeCosetModule.invariantsAction_single`: a multiple `c [D]` of a double coset acts as `c`
  times the action of `D`.
* `HeckeCosetModule.coe_invariantsAction_apply`: `f` acts by `v ↦ ∑_{gH} f(g) ρ(g) v`, the Hecke
  operator (`Representation.heckeOperator`) of `f` viewed as a function on `G`.
* `HeckeCosetModule.coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem`: the action of a
  double coset `D = ⊔ᵢ bᵢ H` on an invariant vector `v` is `∑ᵢ ρ(bᵢ) v`;
  `HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem`: the same for
  the double coset of a given element `g ∈ Δ`, with `H g H = ⊔ᵢ bᵢ H`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §§3.1, 3.4.
-/

public section

open DoubleCoset Representation

open scoped HeckeCosetModule

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] {Δ : Submonoid G}
  {H : Subgroup G} (ρ : Representation R G V)

namespace HeckeCosetModule

/-- The `R`-linear map `𝕋 Δ H R → End(V^H)` sending `∑_D c_D [D]` to `∑_D c_D [D]`, where a double
coset `D = ⊔ᵢ bᵢ H` acts on the `H`-invariants by `v ↦ ∑ᵢ ρ(bᵢ) v`. It is multiplicative, see
`HeckeCosetModule.invariantsAction`. -/
noncomputable def invariantsActionLinearMap :
    𝕋 Δ H R →ₗ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  Finsupp.linearCombination R fun D ↦ D.invariantsHecke ρ

/-- `HeckeCosetModule.invariantsActionLinearMap` is the sum of the actions of the double cosets,
weighted by the coefficients. -/
theorem invariantsActionLinearMap_apply (f : 𝕋 Δ H R) :
    invariantsActionLinearMap ρ f = f.sum fun D c ↦ c • D.invariantsHecke ρ :=
  Finsupp.linearCombination_apply R f

/-- A multiple `c [D]` of a double coset acts as `c` times the action of `D`. -/
@[simp]
theorem invariantsActionLinearMap_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsActionLinearMap ρ (single R D c) = c • D.invariantsHecke ρ :=
  sum_single_index R (zero_smul R _)

variable [IsHeckeTriple Δ H H]

/-- **The action of the Hecke ring on invariants.** For a Hecke pair `(H, Δ)` in `G` and a
representation `ρ` of `G` over a commutative ring `R`, the element `∑_D c_D [D]` of `𝕋 Δ H R` acts
on the `H`-invariants by `∑_D c_D [D]`, where a double coset `D = ⊔ᵢ bᵢ H` acts by
`v ↦ ∑ᵢ ρ(bᵢ) v`. This is an `R`-algebra homomorphism. -/
noncomputable def invariantsAction :
    𝕋 Δ H R →ₐ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  AlgHom.ofLinearMap (invariantsActionLinearMap ρ)
    (by rw [one_def, invariantsActionLinearMap_single, one_smul, HeckeCoset.invariantsHecke_one])
    ((invariantsActionLinearMap ρ).map_mul_of_basis fun D₁ D₂ ↦ by
      rw [mul_def, invariantsActionLinearMap_single, invariantsActionLinearMap_single, one_smul,
        one_smul, Module.End.mul_eq_comp, HeckeCoset.invariantsHecke_comp,
        invariantsActionLinearMap_apply])

/-- `HeckeCosetModule.invariantsAction` is `HeckeCosetModule.invariantsActionLinearMap`. -/
@[simp]
theorem toLinearMap_invariantsAction :
    (invariantsAction ρ).toLinearMap = invariantsActionLinearMap (Δ := Δ) (H := H) ρ :=
  AlgHom.toLinearMap_ofLinearMap _ _ _

/-- **The action of a multiple of a double coset**: `c [D]` acts as `c` times the action of `D`. -/
@[simp]
theorem invariantsAction_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsAction ρ (single R D c) = c • D.invariantsHecke ρ :=
  invariantsActionLinearMap_single ρ D c

/-- **The action of the Hecke ring as a Hecke operator.** An element `f = ∑_D c_D [D]` of
`𝕋 Δ H R` acts on an `H`-invariant vector `v` by `v ↦ ∑_{gH} f(g) ρ(g) v`, the Hecke operator of
the function `f(g) = ∑_D c_D 1_D(g)` on `G`. -/
theorem coe_invariantsAction_apply (f : 𝕋 Δ H R) (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ f v : V) = ρ.heckeOperator H
      (fun g ↦ ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H H).indicator 1 g) v := by
  rw [heckeOperator_sum _ _ _ fun D _ ↦
      (Subgroup.isCosetSystem_out_mul H H (D.rep : G)).finite_support_indicator 1,
    ← AlgHom.toLinearMap_apply, toLinearMap_invariantsAction, invariantsActionLinearMap_apply,
    sum_def, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, HeckeCoset.coe_invariantsHecke]

/-- **The action of a double coset through its left cosets.** If `D = ⊔ᵢ bᵢ H` for a finite coset
system `b`, then `D` acts on an `H`-invariant vector `v` by `∑ᵢ ρ(bᵢ) v`. -/
theorem coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem (D : HeckeCoset Δ H H)
    {ι : Type*} [Fintype ι] {b : ι → G} (hb : H.IsCosetSystem H (D.rep : G) b)
    (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ (single R D 1) v : V) = ∑ i, ρ (b i) (v : V) := by
  rw [invariantsAction_single, one_smul, D.invariantsHecke_eq_sum_of_isCosetSystem ρ hb]

/-- **The action of the double coset of an element through its left cosets.** If `H g H = ⊔ᵢ bᵢ H`
for `g ∈ Δ` and a finite coset system `b`, then the double coset of `g` acts on an `H`-invariant
vector `v` by `∑ᵢ ρ(bᵢ) v`. -/
theorem coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem (g : Δ) {ι : Type*}
    [Fintype ι] {b : ι → G} (hb : H.IsCosetSystem H (g : G) b)
    (v : invariants (ρ.comp H.subtype)) :
    (invariantsAction ρ (single R (HeckeCoset.mk H H g) 1) v : V) = ∑ i, ρ (b i) (v : V) :=
  coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem ρ _
    ((Subgroup.isCosetSystem_congr_of_mem (HeckeCoset.rep_mk_mem_doubleCoset g)).mpr hb) v

end HeckeCosetModule
