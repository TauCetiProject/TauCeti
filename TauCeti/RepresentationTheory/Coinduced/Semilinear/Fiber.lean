/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Fiber.Basic
public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Basic

/-!
# Induction from a fibre over a split algebra

Let `A` be a commutative `k`-algebra with an action of a group `G` by `k`-algebra automorphisms,
and let `V` be an `A`-module with a semilinear action of `G`,
`g • (a • v) = (g • a) • (g • v)`. The group `G` acts on the right on the set `Σ_A` of points
`ψ : A →ₐ[k] k`, with stabilizer `G_ψ = AlgHom.stabilizer G ψ`, and `G_ψ` acts on the fibre
`V_ψ = κ(ψ) ⊗_A V` (`AlgHom.Fiber`) so that the map `AlgHom.toFiber ψ V : V → V_ψ` is
`G_ψ`-equivariant. Its lift to the coinduced module is the `G`-equivariant map
`AlgHom.toCoindFiber G ψ V : v ↦ (g ↦ 1 ⊗ g • v)` from `V` to the module `Ind_{G_ψ}^G V_ψ` of
functions `f : G → V_ψ` with `f (h * g) = h • f g` for `h ∈ G_ψ` (`TauCeti.SemilinearCoind`), on
which `A` acts by `(a • f) g = (g • a) • f g`.

When `A` is split (`Σ_A` is finite and evaluation `A → (Σ_A → k)` is bijective) and `G` acts
transitively on `Σ_A`, this map is bijective (`AlgHom.toCoindFiber_bijective`): `V` is induced from
the representation `V_ψ` of `G_ψ`. This is deduced from the decomposition of `V` into the product
of its fibres (`AlgHom.pi_toFiber_bijective`), since `g ∈ G` carries the kernel of the map to the
fibre at `ψ ∘ g` onto that of the map to the fibre at `ψ` (`AlgHom.toFiber_smul_eq_zero_iff`).

In the application, `A` is a split finite-dimensional commutative `ℚ_p`-algebra with a continuous
action of a profinite group `G` that is transitive on `Σ_A`, and `V` is a continuous
representation of `G` that is a compatible `A`-module; then `V` is induced from the representation
`V_ψ` of `G_ψ`. (The stabilizers are then open subgroups of finite index; this file has no
topology and does not prove that.)

## Main definitions

* `AlgHom.toCoindFiber G ψ V`: the `G`-equivariant map `V → Ind_{G_ψ}^G (κ(ψ) ⊗_A V)`,
  `v ↦ (g ↦ 1 ⊗ g • v)`.

## Main results

* `AlgHom.toCoindFiber_bijective`: a semilinear module over a split algebra on whose points `G`
  acts transitively is induced from its fibre at any point.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Example 4.5 and §6.1.
-/

public section

open TauCeti

namespace AlgHom

variable {k A G : Type*} [CommRing k] [CommRing A] [Algebra k A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G k A]
  (ψ : A →ₐ[k] k) (V : Type*) [AddCommGroup V] [Module A V] [DistribMulAction G V]
  [SMulDistribClass G A V]

variable (G) in
/-- The `G`-equivariant map `v ↦ (g ↦ 1 ⊗ g • v)` from a semilinear `G`-module `V` over `A` to the
module `Ind_{G_ψ}^G (κ(ψ) ⊗_A V)` induced from its fibre at a point `ψ`: the lift to the coinduced
module (`TauCeti.SemilinearCoind.lift`) of the `G_ψ`-equivariant map `AlgHom.toFiber ψ V`. -/
noncomputable def toCoindFiber : V →ₗ[A] SemilinearCoind A (ψ.stabilizer G) (ψ.Fiber V) :=
  SemilinearCoind.lift (ψ.toFiber V) (toFiber_smul ψ)

variable {V}

@[simp]
theorem toCoindFiber_apply_apply (v : V) (g : G) :
    toCoindFiber G ψ V v g = ψ.toFiber V (g • v) := by
  simp [toCoindFiber]

/-- The map to the module induced from a fibre is `G`-equivariant. -/
theorem toCoindFiber_smul (g : G) (v : V) :
    toCoindFiber G ψ V (g • v) = g • toCoindFiber G ψ V v :=
  SemilinearCoind.lift_smul (H := ψ.stabilizer G) _ _ g v

/-- **A module over a split algebra is induced from any of its fibres** when `G` acts transitively
on the points: if `Σ_A` is finite, evaluation `A → (Σ_A → k)` is bijective and `G` acts
transitively on `Σ_A`, then `v ↦ (g ↦ 1 ⊗ g • v)` is a `G`-equivariant isomorphism from `V` onto
`Ind_{G_ψ}^G (κ(ψ) ⊗_A V)`. -/
theorem toCoindFiber_bijective [_root_.Finite (A →ₐ[k] k)]
    [MulAction.IsPretransitive Gᵐᵒᵖ (A →ₐ[k] k)]
    (hA : Function.Bijective (AlgHom.pi fun ψ : A →ₐ[k] k ↦ ψ)) :
    Function.Bijective (toCoindFiber G ψ V) := by
  -- For every point `ψ'` choose `γ ψ'` with `ψ' = ψ ∘ γ ψ'`.
  have hex (ψ' : A →ₐ[k] k) : ∃ g : G, MulOpposite.op g • ψ = ψ' :=
    let ⟨x, hx⟩ := MulAction.exists_smul_eq Gᵐᵒᵖ ψ ψ'
    ⟨x.unop, hx⟩
  choose γ hγ using hex
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun f ↦ ?_⟩
  · -- `v` vanishes in the fibre at `ψ'` because `γ ψ' • v` vanishes in the fibre at `ψ`.
    refine (injective_iff_map_eq_zero _).1 (pi_toFiber_bijective hA).1 v (funext fun ψ' ↦ ?_)
    have h := (toFiber_smul_eq_zero_iff ψ (γ ψ') v).1 (by simpa using congr($hv (γ ψ')))
    rw [hγ] at h
    simpa only [LinearMap.pi_apply, Pi.zero_apply] using h
  -- Lift `f (γ ψ')` to `w ψ'`, and take `v` with image `(γ ψ')⁻¹ • w ψ'` in each fibre at `ψ'`.
  choose w hw using fun ψ' ↦ toFiber_surjective ψ V (f (γ ψ'))
  obtain ⟨v, hv⟩ := (pi_toFiber_bijective hA).2 fun ψ' ↦ ψ'.toFiber V ((γ ψ')⁻¹ • w ψ')
  refine ⟨v, SemilinearCoind.ext fun g ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁, MulOpposite.op g • ψ = ψ₁ := ⟨_, rfl⟩
  have hmem : g * (γ ψ₁)⁻¹ ∈ ψ.stabilizer G := by
    refine AlgHom.mem_stabilizer_iff.2 fun a ↦ ?_
    have h := congr($(hγ ψ₁) ((γ ψ₁)⁻¹ • a))
    rw [AlgHom.op_smul_apply, smul_inv_smul] at h
    rw [mul_smul, ← AlgHom.op_smul_apply g ψ, hψ₁, h]
  have h : ψ.toFiber V (g • v) = ψ.toFiber V (g • (γ ψ₁)⁻¹ • w ψ₁) := by
    rw [← sub_eq_zero, ← map_sub, ← smul_sub, toFiber_smul_eq_zero_iff, hψ₁, map_sub, sub_eq_zero]
    simpa only [LinearMap.pi_apply] using congr_fun hv ψ₁
  rw [toCoindFiber_apply_apply, h, smul_smul]
  calc ψ.toFiber V ((g * (γ ψ₁)⁻¹) • w ψ₁)
      = (⟨_, hmem⟩ : ψ.stabilizer G) • ψ.toFiber V (w ψ₁) := by
        rw [← toFiber_smul, Subgroup.mk_smul]
    _ = f g := by rw [hw, ← SemilinearCoind.map_mul_left, Subgroup.coe_mk, inv_mul_cancel_right]

end AlgHom
