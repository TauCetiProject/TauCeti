/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Algebra.Tower
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.Representation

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
their actions (`HeckeCoset.invariantsHecke_comp`). Through it the `H`-invariants are a module over
`𝕋 Δ H R` (`HeckeCosetModule.instModuleInvariants`).

The linear extension exists at mixed levels: `HeckeCosetModule Δ Γ₁ Γ₂ R` acts by maps from the
`Γ₂`-invariants to the `Γ₁`-invariants (`HeckeCosetModule.invariantsActionLinearMap`), and the
convolution product `HeckeCosetModule.mul` acts by composition
(`HeckeCosetModule.invariantsActionLinearMap_mul`).

In the opposite convention a double coset `D = Γ₁ g Γ₂ = ⊔ᵢ Γ₁ aᵢ` acts through its
decomposition into right cosets, by `v ↦ ∑ᵢ ρ(aᵢ⁻¹) v`, from `Γ₁`-invariants to
`Γ₂`-invariants (`HeckeCoset.invariantsHeckeOpposite`, in
`TauCeti.NumberTheory.HeckeRing.Representation`). This is the action of the inverted double
coset `D⁻¹ = Γ₂ g⁻¹ Γ₁` of the inverse submonoid `Δ⁻¹` (`HeckeCoset.invEquiv`); by the
anti-isomorphism of `TauCeti.NumberTheory.HeckeRing.Inversion` it reverses composition
(`HeckeCoset.invariantsHeckeOpposite_comp`). Composing the action of `𝕋 Δ⁻¹ H R` with the
anti-isomorphism `HeckeCosetModule.invAlgEquiv` makes the `H`-invariants a module over the
opposite ring `(𝕋 Δ H R)ᵐᵒᵖ` (`HeckeCosetModule.invariantsActionOpposite`).

## Main definitions

* `HeckeCosetModule.invariantsActionLinearMap`: the linear extension of the actions of the
  double cosets, from the `Γ₂`-invariants to the `Γ₁`-invariants of `ρ`.
* `HeckeCosetModule.invariantsAction`: the case `Γ₁ = Γ₂ = H` as an `R`-algebra homomorphism.
* `HeckeCosetModule.instModuleInvariants`: the `H`-invariants as a module over `𝕋 Δ H R`.
* `HeckeCosetModule.invariantsSubmodule`: the invariant vectors in a stable subspace of a
  representation, as a submodule for the Hecke ring.
* `HeckeCosetModule.invariantsActionOpposite`: the action of the opposite Hecke ring
  `(𝕋 Δ H R)ᵐᵒᵖ` on the `H`-invariants.

## Main results

* `HeckeCosetModule.invariantsActionLinearMap_mul`: at mixed levels, the convolution product acts
  as the composition of the actions.
* `HeckeCosetModule.coe_invariantsActionLinearMap_mem`: at mixed levels, the action preserves
  stable submodules.
* `HeckeCosetModule.invariantsAction_single`: a multiple `c [D]` of a double coset acts as `c`
  times the action of `D`.
* `HeckeCosetModule.coe_invariantsAction_apply`: `f` acts by `v ↦ ∑_{gH} f(g) ρ(g) v`, the Hecke
  operator (`Representation.heckeOperator`) of `f` viewed as a function on `G`.
  `HeckeCosetModule.coe_invariantsActionLinearMap_apply` is the same at mixed levels.
* `HeckeCosetModule.coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem`: the action of a
  double coset `D = ⊔ᵢ bᵢ H` on an invariant vector `v` is `∑ᵢ ρ(bᵢ) v`;
  `HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem`: the same for
  the double coset of a given element `g ∈ Δ`, with `H g H = ⊔ᵢ bᵢ H`.
* `HeckeCoset.invariantsHeckeOpposite_comp`: the opposite actions compose in the reverse order,
  with the multiplicities of `HeckeCosetModule.mul`.
* `HeckeCosetModule.invariantsActionOpposite_op_single`: `op (c [D])` acts as `c` times the
  opposite action of `D`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §§3.1, 3.4.
-/

public section

open DoubleCoset Representation

open scoped HeckeCosetModule Pointwise

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] {Δ : Submonoid G}
  {H Γ₁ Γ₂ Γ₃ : Subgroup G} (ρ : Representation R G V)

namespace HeckeCosetModule

/-- The `R`-linear map `HeckeCosetModule Δ Γ₁ Γ₂ R → Hom(V^Γ₂, V^Γ₁)` sending `∑_D c_D [D]` to
`∑_D c_D [D]`, where a double coset `D = ⊔ᵢ bᵢ Γ₂` acts on the `Γ₂`-invariants by
`v ↦ ∑ᵢ ρ(bᵢ) v`. It turns the convolution product into composition, see
`HeckeCosetModule.invariantsActionLinearMap_mul`. -/
noncomputable def invariantsActionLinearMap :
    HeckeCosetModule Δ Γ₁ Γ₂ R →ₗ[R]
      invariants (ρ.comp Γ₂.subtype) →ₗ[R] invariants (ρ.comp Γ₁.subtype) :=
  Finsupp.linearCombination R fun D ↦ D.invariantsHecke ρ

/-- `HeckeCosetModule.invariantsActionLinearMap` is the sum of the actions of the double cosets,
weighted by the coefficients. -/
theorem invariantsActionLinearMap_apply (f : HeckeCosetModule Δ Γ₁ Γ₂ R) :
    invariantsActionLinearMap ρ f = f.sum fun D c ↦ c • D.invariantsHecke ρ :=
  Finsupp.linearCombination_apply R f

/-- A multiple `c [D]` of a double coset acts as `c` times the action of `D`. -/
@[simp]
theorem invariantsActionLinearMap_single (D : HeckeCoset Δ Γ₁ Γ₂) (c : R) :
    invariantsActionLinearMap ρ (single R D c) = c • D.invariantsHecke ρ :=
  sum_single_index R (zero_smul R _)

/-- **The action at mixed levels as a Hecke operator.** An element `f = ∑_D c_D [D]` of
`HeckeCosetModule Δ Γ₁ Γ₂ R` acts on a `Γ₂`-invariant vector `v` by `v ↦ ∑_{g Γ₂} f(g) ρ(g) v`, the
Hecke operator of the function `f(g) = ∑_D c_D 1_D(g)` on `G`. -/
theorem coe_invariantsActionLinearMap_apply [IsHeckeTriple Δ Γ₁ Γ₂]
    (f : HeckeCosetModule Δ Γ₁ Γ₂ R) (v : invariants (ρ.comp Γ₂.subtype)) :
    (invariantsActionLinearMap ρ f v : V) = ρ.heckeOperator Γ₂
      (fun g ↦ ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) Γ₁ Γ₂).indicator 1 g) v := by
  rw [heckeOperator_sum _ _ _ fun D _ ↦
      (Subgroup.isCosetSystem_out_mul Γ₁ Γ₂ (D.rep : G)).finite_support_indicator 1,
    invariantsActionLinearMap_apply, sum_def, LinearMap.sum_apply, LinearMap.sum_apply,
    Submodule.coe_sum]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, HeckeCoset.coe_invariantsHecke]

variable {ρ} in
/-- **The Hecke coset module preserves stable submodules**: if `Γ₁ ≤ Δ` and `W` is stable under
`ρ(g)` for `g ∈ Δ`, then every element of `HeckeCosetModule Δ Γ₁ Γ₂ R` maps the `Γ₂`-invariant
vectors in `W` into `W`. -/
theorem coe_invariantsActionLinearMap_mem (h₁ : Γ₁.toSubmonoid ≤ Δ) {W : Submodule R V}
    (hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W) (f : HeckeCosetModule Δ Γ₁ Γ₂ R)
    {v : invariants (ρ.comp Γ₂.subtype)} (hv : (v : V) ∈ W) :
    (invariantsActionLinearMap ρ f v : V) ∈ W := by
  rw [invariantsActionLinearMap_apply, sum_def, LinearMap.sum_apply, Submodule.coe_sum]
  refine W.sum_mem fun D _ ↦ W.smul_mem _ ?_
  rcases finite_or_infinite (DecompQuotient Γ₁ Γ₂ (D.rep : G)) with h | h
  · have := Fintype.ofFinite (DecompQuotient Γ₁ Γ₂ (D.rep : G))
    rw [HeckeCoset.invariantsHecke_apply]
    exact W.sum_mem fun i _ ↦ hW _ (Δ.mul_mem (h₁ i.out.property) D.rep.property) _ hv
  · simp [HeckeCoset.invariantsHecke_eq_zero_of_infinite]

/-- **The convolution product acts by composition**, at mixed levels: for
`f ∈ HeckeCosetModule Δ Γ₁ Γ₂ R` and `g ∈ HeckeCosetModule Δ Γ₂ Γ₃ R`, the product `f * g` acts on
the `Γ₃`-invariants by `g` followed by `f`. -/
theorem invariantsActionLinearMap_mul [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
    (f : HeckeCosetModule Δ Γ₁ Γ₂ R) (g : HeckeCosetModule Δ Γ₂ Γ₃ R) :
    invariantsActionLinearMap ρ (mul R f g) =
      invariantsActionLinearMap ρ f ∘ₗ invariantsActionLinearMap ρ g := by
  have : IsHeckeTriple Δ Γ₁ Γ₃ := .trans (H₂ := Γ₂)
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp [zero_mul]
  | hadd f₁ f₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, LinearMap.add_comp]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp [mul_zero]
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, LinearMap.comp_add]
    | hsingle D₂ b =>
      have h := HeckeCoset.invariantsHecke_comp D₁ D₂ ρ
      rw [← invariantsActionLinearMap_apply, mul_single_single, one_smul, one_smul] at h
      rw [mul_single_single, map_smul, map_smul, ← h, invariantsActionLinearMap_single,
        invariantsActionLinearMap_single, LinearMap.smul_comp, LinearMap.comp_smul]

variable [IsHeckeTriple Δ H H]

/-- **The action of the Hecke ring on invariants.** For a Hecke pair `(H, Δ)` in `G` and a
representation `ρ` of `G` over a commutative ring `R`, the element `∑_D c_D [D]` of `𝕋 Δ H R` acts
on the `H`-invariants by `∑_D c_D [D]`, where a double coset `D = ⊔ᵢ bᵢ H` acts by
`v ↦ ∑ᵢ ρ(bᵢ) v`. This is an `R`-algebra homomorphism. -/
noncomputable def invariantsAction :
    𝕋 Δ H R →ₐ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  AlgHom.ofLinearMap (invariantsActionLinearMap ρ)
    (by rw [one_def, invariantsActionLinearMap_single, one_smul, HeckeCoset.invariantsHecke_one])
    (invariantsActionLinearMap_mul ρ)

/-- `HeckeCosetModule.invariantsAction` is `HeckeCosetModule.invariantsActionLinearMap`. -/
@[simp]
theorem toLinearMap_invariantsAction :
    (invariantsAction ρ).toLinearMap = invariantsActionLinearMap (Δ := Δ) (Γ₁ := H) (Γ₂ := H) ρ :=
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
  rw [← AlgHom.toLinearMap_apply, toLinearMap_invariantsAction, coe_invariantsActionLinearMap_apply]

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

/-- **The invariants are a module over the Hecke ring**: for a Hecke pair `(H, Δ)`, the ring
`𝕋 Δ H R` acts on the `H`-invariants of `ρ` through `HeckeCosetModule.invariantsAction`. -/
noncomputable instance instModuleInvariants :
    Module (𝕋 Δ H R) (invariants (ρ.comp H.subtype)) :=
  Module.compHom _ (invariantsAction ρ).toRingHom

/-- The scalar action of the Hecke ring on the invariants is `HeckeCosetModule.invariantsAction`. -/
theorem smul_invariants_def (f : 𝕋 Δ H R) (v : invariants (ρ.comp H.subtype)) :
    f • v = invariantsAction ρ f v :=
  (rfl)

/-- The action of the Hecke ring on the invariants extends the scalar action of `R`. -/
instance instIsScalarTowerInvariants :
    IsScalarTower R (𝕋 Δ H R) (invariants (ρ.comp H.subtype)) :=
  (invariantsAction ρ).isScalarTower_compHom

/-- **The Hecke module of a stable subspace.** Let `W` be a subspace of a representation `ρ` of `G`
which is stable under `ρ(g)` for `g ∈ Δ`. The `H`-invariant vectors in `W` form a submodule for the
Hecke ring `𝕋 Δ H R`. -/
noncomputable def invariantsSubmodule (H : Subgroup G) [IsHeckeTriple Δ H H]
    (W : Submodule R V) (hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W) :
    Submodule (𝕋 Δ H R) (invariants (ρ.comp H.subtype)) where
  toAddSubmonoid := (W.comap (invariants (ρ.comp H.subtype)).subtype).toAddSubmonoid
  smul_mem' f _ hv := by
    rw [smul_invariants_def, ← AlgHom.toLinearMap_apply, toLinearMap_invariantsAction]
    exact coe_invariantsActionLinearMap_mem (IsHeckeTriple.left_le H) hW f hv

variable {ρ} in
@[simp]
theorem mem_invariantsSubmodule {W : Submodule R V} {hW : ∀ g ∈ Δ, ∀ w ∈ W, ρ g w ∈ W}
    {v : invariants (ρ.comp H.subtype)} : v ∈ invariantsSubmodule ρ H W hW ↔ (v : V) ∈ W :=
  Iff.rfl

end HeckeCosetModule

namespace HeckeCoset

/-- **The opposite actions compose in the reverse order.** For composable double cosets `D₁`
and `D₂`, applying the opposite action of `D₁` and then that of `D₂` is the opposite action of
the mixed-level product `[D₁] * [D₂]`, weighted by its coefficients. -/
theorem invariantsHeckeOpposite_comp [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
    [IsHeckeTriple Δ Γ₁ Γ₃] (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃) :
    (D₂.invariantsHeckeOpposite ρ).comp (D₁.invariantsHeckeOpposite ρ) =
      (HeckeCosetModule.mul R (HeckeCosetModule.single R D₁ 1)
        (HeckeCosetModule.single R D₂ 1)).sum fun E c ↦ c • E.invariantsHeckeOpposite ρ := by
  rw [invariantsHeckeOpposite_def, invariantsHeckeOpposite_def, invariantsHecke_comp,
    ← HeckeCosetModule.invLinearEquiv_single, ← HeckeCosetModule.invLinearEquiv_single,
    ← HeckeCosetModule.invLinearEquiv_mul, HeckeCosetModule.sum_invLinearEquiv]
  simp only [invariantsHeckeOpposite_def]

end HeckeCoset

namespace HeckeCosetModule

variable [IsHeckeTriple Δ H H]

/-- **The action of the opposite Hecke ring on invariants.** The element `op f` of
`(𝕋 Δ H R)ᵐᵒᵖ` acts on the `H`-invariants of `ρ` through the inversion `ι(f) ∈ 𝕋 Δ⁻¹ H R`; a double
coset acts by `HeckeCoset.invariantsHeckeOpposite`. This is an `R`-algebra homomorphism, so the
`H`-invariants are a right module over `𝕋 Δ H R`. -/
noncomputable def invariantsActionOpposite :
    (𝕋 Δ H R)ᵐᵒᵖ →ₐ[R] Module.End R (invariants (ρ.comp H.subtype)) :=
  (invariantsAction (Δ := Δ⁻¹) ρ).comp (AlgEquiv.opComm (invAlgEquiv R)).toAlgHom

/-- `op f` acts as the inversion of `f` in `𝕋 Δ⁻¹ H R`. -/
@[simp]
theorem invariantsActionOpposite_op (f : 𝕋 Δ H R) :
    invariantsActionOpposite ρ (MulOpposite.op f) = invariantsAction ρ (invLinearEquiv R f) := by
  simp [invariantsActionOpposite]

/-- A multiple `c [D]` of a double coset acts in the opposite convention as `c` times
`HeckeCoset.invariantsHeckeOpposite`. -/
theorem invariantsActionOpposite_op_single (D : HeckeCoset Δ H H) (c : R) :
    invariantsActionOpposite ρ (MulOpposite.op (single R D c)) =
      c • D.invariantsHeckeOpposite ρ := by
  rw [invariantsActionOpposite_op, invLinearEquiv_single, invariantsAction_single,
    HeckeCoset.invariantsHeckeOpposite_def]

end HeckeCosetModule
