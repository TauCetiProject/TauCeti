/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Inversion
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

In the opposite convention a double coset `D = Γ₁ g Γ₂ = ⊔ᵢ Γ₁ aᵢ` of a Hecke triple
`(Γ₁, Δ, Γ₂)` acts through its decomposition into right cosets, by `v ↦ ∑ᵢ ρ(aᵢ⁻¹) v`, now from
`Γ₁`-invariants to `Γ₂`-invariants (`HeckeCoset.invariantsHeckeOpposite`). This is the action of
the inverted double coset `D⁻¹ = Γ₂ g⁻¹ Γ₁` of the inverse submonoid `Δ⁻¹`
(`HeckeCoset.invEquiv`), and it reverses composition
(`HeckeCoset.invariantsHeckeOpposite_comp`). Composing the action of `𝕋 Δ⁻¹ H R` with the
anti-isomorphism `HeckeCosetModule.invAlgEquiv` makes the `H`-invariants a module over the
opposite ring `(𝕋 Δ H R)ᵐᵒᵖ` (`HeckeCosetModule.invariantsActionOpposite`).

## Main definitions

* `HeckeCosetModule.invariantsActionLinearMap`: the linear extension of the actions of the
  double cosets on the `H`-invariants of `ρ`.
* `HeckeCosetModule.invariantsAction`: the same map as an `R`-algebra homomorphism.
* `HeckeCoset.invariantsHeckeOpposite`: the action of a double coset in the opposite convention.
* `HeckeCosetModule.invariantsActionOpposite`: the action of the opposite Hecke ring
  `(𝕋 Δ H R)ᵐᵒᵖ` on the `H`-invariants.

## Main results

* `HeckeCosetModule.invariantsAction_single`: a multiple `c [D]` of a double coset acts as `c`
  times the action of `D`.
* `HeckeCosetModule.coe_invariantsAction_apply`: `f` acts by `v ↦ ∑_{gH} f(g) ρ(g) v`, the Hecke
  operator (`Representation.heckeOperator`) of `f` viewed as a function on `G`.
* `HeckeCosetModule.coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem`: the action of a
  double coset `D = ⊔ᵢ bᵢ H` on an invariant vector `v` is `∑ᵢ ρ(bᵢ) v`;
  `HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem`: the same for
  the double coset of a given element `g ∈ Δ`, with `H g H = ⊔ᵢ bᵢ H`.
* `HeckeCoset.invariantsHeckeOpposite_eq_sum_of_rightCosets`: if `D = ⊔ᵢ Γ₁ aᵢ`, the opposite
  action of `D` is `v ↦ ∑ᵢ ρ(aᵢ⁻¹) v`; `HeckeCoset.invariantsHeckeOpposite_apply` is the same at the
  chosen representatives `HeckeCoset.rightCosetRep`.
* `HeckeCoset.invariantsHeckeOpposite_comp` and `HeckeCoset.invariantsHeckeOpposite_one`: the
  opposite actions compose in the reverse order, with the multiplicities of
  `HeckeCosetModule.mul`, and the identity double coset acts as the identity.
* `HeckeCoset.invariantsHeckeOpposite_map`: the opposite actions commute with intertwining maps.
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
  {H : Subgroup G} [IsHeckeTriple Δ H H] (ρ : Representation R G V)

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

namespace HeckeCoset

variable {Γ₁ Γ₂ Γ₃ : Subgroup G}

/-- **The Hecke operator of a double coset in the opposite convention.** For a double coset
`D = Γ₁ g Γ₂ = ⊔ᵢ Γ₁ aᵢ` that is a finite union of right cosets of `Γ₁` (as it is for a Hecke
triple `(Γ₁, Δ, Γ₂)`), the operator from `Γ₁`-invariants to `Γ₂`-invariants sending `v` to
`∑ᵢ ρ(aᵢ⁻¹) v` (`HeckeCoset.invariantsHeckeOpposite_eq_sum_of_rightCosets`). It is the operator
`HeckeCoset.invariantsHecke` of the inverted double coset `Γ₂ g⁻¹ Γ₁` of `Δ⁻¹`. -/
noncomputable def invariantsHeckeOpposite (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))] :
    invariants (ρ.comp Γ₁.subtype) →ₗ[R] invariants (ρ.comp Γ₂.subtype) :=
  (invEquiv D).invariantsHecke ρ

/-- The opposite action of `D` is the action of the inverted double coset. -/
theorem invariantsHeckeOpposite_def (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))] :
    D.invariantsHeckeOpposite ρ = (invEquiv D).invariantsHecke ρ :=
  (rfl)

/-- **The opposite action through right cosets.** If the right cosets `Γ₁ aᵢ` are pairwise
distinct and cover `D = Γ₁ g Γ₂`, then `D` acts on a `Γ₁`-invariant vector `v` by
`∑ᵢ ρ(aᵢ⁻¹) v`. -/
theorem invariantsHeckeOpposite_eq_sum_of_rightCosets (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))] {ι : Type*} [Fintype ι] {a : ι → G}
    (hcover : doubleCoset (D.rep : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G))
    (v : invariants (ρ.comp Γ₁.subtype)) :
    (D.invariantsHeckeOpposite ρ v : V) = ∑ i, ρ (a i)⁻¹ (v : V) :=
  (invEquiv D).invariantsHecke_eq_sum_of_isCosetSystem ρ
    ((Subgroup.isCosetSystem_congr_of_mem (rep_invEquiv_mem_doubleCoset D)).mpr
      (Subgroup.isCosetSystem_inv_of_rightCosets hcover hinj)) v

/-- The opposite action of `D` is the sum over the inverses of the chosen right-coset
representatives `HeckeCoset.rightCosetRep`. -/
theorem invariantsHeckeOpposite_apply (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))]
    [Fintype (DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹)] (v : invariants (ρ.comp Γ₁.subtype)) :
    (D.invariantsHeckeOpposite ρ v : V) =
      ∑ w : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹, ρ (rightCosetRep D w)⁻¹ (v : V) := by
  refine D.invariantsHeckeOpposite_eq_sum_of_rightCosets ρ ?_ (op_rightCosetRep_smul_injective D) v
  rw [rep_def]
  exact doubleCoset_eq_iUnion_rightCosetRep D

variable {ρ} in
/-- An intertwining map `φ` commutes with the opposite actions of a double coset on the
invariants of its source and target. -/
theorem invariantsHeckeOpposite_map (D : HeckeCoset Δ Γ₁ Γ₂)
    [Finite (DecompQuotient Γ₂ Γ₁ ((invEquiv D).rep : G))] {W : Type*} [AddCommGroup W]
    [Module R W] {σ : Representation R G W}
    (φ : ρ.IntertwiningMap σ) :
    (φ.res Γ₂.subtype).invariantsMap ∘ₗ D.invariantsHeckeOpposite ρ =
      D.invariantsHeckeOpposite σ ∘ₗ (φ.res Γ₁.subtype).invariantsMap :=
  (invEquiv D).invariantsHecke_map φ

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

/-- The identity double coset acts as the identity in the opposite convention. -/
@[simp]
theorem invariantsHeckeOpposite_one :
    (1 : HeckeCoset Δ H H).invariantsHeckeOpposite ρ = 1 := by
  rw [invariantsHeckeOpposite_def, invEquiv_one, invariantsHecke_one]

end HeckeCoset

namespace HeckeCosetModule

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
