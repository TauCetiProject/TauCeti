/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.IsometricAction
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.Topology.Algebra.UniformMulAction

/-!
# The Galois action on `ℂ_p`

Let `K` be a field between `ℚ_p` and its algebraic closure `PadicAlgCl p`, for instance a finite
extension of `ℚ_p` inside `PadicAlgCl p`, and let `G_K = Gal(PadicAlgCl p / K)` carry its Krull
topology. Every element of `G_K` fixes `ℚ_p`, so it preserves the spectral norm of
`PadicAlgCl p` (`AlgEquiv.norm_apply`): `G_K` acts on `PadicAlgCl p` by isometries
(`PadicAlgCl.instIsIsometricSMul`, in `TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic`).
This file records the consequences for the completion `ℂ_p = PadicComplex p`, on which
`σ ∈ G_K` acts by the extension `UniformSpace.Completion.map σ` of `σ` by continuity
(`UniformSpace.Completion.algEquiv_smul_def`).

All of the following structure is then inferred from instances.

* `ℂ_p` is a `G_K`-module by ring automorphisms (`MulSemiringAction`) commuting with `ℚ_p`
  (`SMulCommClass`), so `MulSemiringAction.toAlgAut G_K ℚ_[p] ℂ_[p]` is a group homomorphism
  from `G_K` to the `ℚ_p`-algebra automorphisms of `ℂ_p`, and `smul_algebraMap` says that every
  `σ` fixes `ℚ_p`.
* Every `σ` acts by an isometry (`IsIsometricSMul`), so it preserves the norm
  (`IsIsometricSMul.norm_smul`), and the action is faithful (`FaithfulSMul`).
* The action map `G_K × ℂ_p → ℂ_p` is jointly continuous (`ContinuousSMul`), by
  `AlgEquiv.continuousSMul_of_isIsometricSMul` on `PadicAlgCl p` and
  `UniformSpace.Completion.continuousSMul_of_isIsometricSMul` on its completion. Continuity of
  each map `x ↦ σ • x` alone does not give this; it uses the isometries together with the
  openness of the stabilizer of each algebraic element.

The general completion lemmas characterize the action: on `PadicAlgCl p` it is `σ` itself
(`UniformSpace.Completion.algEquiv_smul_coe`), and `x ↦ σ • x` is the unique continuous extension
of `σ` to `ℂ_p` (`UniformSpace.Completion.eq_smul_of_continuous`). Importing this file makes
the whole structure above available on `ℂ_p`.

The action `σ • x` that instance search finds on `ℂ_p` is `UniformSpace.Completion.instSMul`,
while generic lemmas such as `smul_add`, `smul_mul'` or `smul_one` reach the action through
`MulSemiringAction`. The two agree only after unfolding past instance transparency, so `rw` and
`simp` cannot use the generic lemmas on `σ • x`. The lemmas `PadicComplex.algEquiv_smul_add` and
its siblings restate them for the action instance search finds.

## Main results

* `UniformSpace.Completion.algEquiv_smul_def`: `σ` acts on `ℂ_p` by
  `UniformSpace.Completion.map σ`.
* `UniformSpace.Completion.algEquiv_smul_coe`: the action on `ℂ_p` extends the action on
  `PadicAlgCl p`.
* `UniformSpace.Completion.eq_smul_of_continuous`: the action of `σ` on `ℂ_p` is the unique
  continuous extension of `σ`.
* `PadicComplex.algEquiv_smul_add`, `PadicComplex.algEquiv_smul_mul` and their siblings: the
  ring-automorphism identities for the action of `σ` on `ℂ_p`, in a form `rw` and `simp` can use.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.1.2.
-/

public section

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)

/-- The action of `σ` on `ℂ_p` is the ring homomorphism `MulSemiringAction.toRingHom` of `σ`;
rewriting with this exposes `map_mul`, `map_prod` and the other ring-homomorphism lemmas. -/
theorem algEquiv_smul_eq_toRingHom (x : ℂ_[p]) :
    σ • x = MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] σ x :=
  rfl

@[simp]
theorem algEquiv_one_smul (x : ℂ_[p]) : (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) • x = x :=
  one_smul (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) x

@[simp]
theorem algEquiv_smul_zero : σ • (0 : ℂ_[p]) = 0 :=
  smul_zero (A := ℂ_[p]) σ

@[simp]
theorem algEquiv_smul_one : σ • (1 : ℂ_[p]) = 1 :=
  map_one (MulDistribMulAction.toMonoidHom ℂ_[p] σ)

theorem algEquiv_smul_add (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  smul_add σ x y

theorem algEquiv_smul_sub (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  smul_sub σ x y

theorem algEquiv_smul_mul (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  smul_mul' σ x y

@[simp]
theorem algEquiv_smul_inv (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ :=
  smul_inv'' σ x

theorem algEquiv_smul_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  Finset.smul_sum (r := σ) (f := f) (s := s)

@[simp]
theorem algEquiv_smul_eq_zero_iff (x : ℂ_[p]) : σ • x = 0 ↔ x = 0 :=
  smul_eq_zero_iff_eq (β := ℂ_[p]) σ (x := x)

theorem algEquiv_mul_smul (x : ℂ_[p]) : (σ * τ) • x = σ • τ • x :=
  mul_smul σ τ x

@[simp]
theorem algEquiv_smul_inv_smul (x : ℂ_[p]) : σ • σ⁻¹ • x = x :=
  smul_inv_smul σ x

@[simp]
theorem algEquiv_inv_smul_smul (x : ℂ_[p]) : σ⁻¹ • σ • x = x :=
  inv_smul_smul σ x

end PadicComplex
