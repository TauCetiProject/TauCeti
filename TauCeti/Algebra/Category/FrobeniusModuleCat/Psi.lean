/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Contraction

/-!
# The operator `ψ` of a linearized Frobenius module

Let `S` be a commutative ring with an endomorphism `σ`, and let `r : S → S` be a *scalar `ψ`*:
an additive map with `r (σ a * s) = a * r s`, that is, an `S`-linear map from the restriction of
scalars of `S` along `σ` to `S`. For the Frobenius `φ` of a ring of periods, `r` is the usual
operator `ψ` with `ψ (φ a * s) = a * ψ s`.

A linearized Frobenius module `M` over `(S, σ)`, with linearization `L : S ⊗_{S,σ} M ≅ M` and
Frobenius `F m = L (1 ⊗ m)`, then carries the operator `ψ = M.psi r : M → M`, the tensor
contraction `s ⊗ m ↦ r s • m` composed with `L⁻¹`. Since `L (s ⊗ m) = s • F m`, it is the unique
additive map with

`ψ (s • F m) = r s • m`,

which is linear in the twisted sense `ψ (σ a • x) = a • ψ x` but not `S`-linear. When `r 1 = 1`
it is a left inverse of the Frobenius, `ψ (F m) = m`. Morphisms of linearized Frobenius modules
commute with `ψ`, and on the unit module `S`, whose Frobenius is `σ`, the operator `ψ` is `r`
itself.

## Main definitions

* `TauCeti.FrobeniusModuleCat.psi`: the operator `ψ` of a linearized Frobenius module.

## Main results

* `TauCeti.FrobeniusModuleCat.psi_eq_linearizationPsi`: `ψ` is the operator `ψ` of the
  linearization.
* `TauCeti.FrobeniusModuleCat.psi_smul_frobenius` and `TauCeti.FrobeniusModuleCat.eq_psi_iff`:
  `ψ (s • F m) = r s • m`, and this characterizes `ψ`.
* `TauCeti.FrobeniusModuleCat.leftInverse_psi_frobenius`: if `r 1 = 1`, then `ψ ∘ F = id`.
* `TauCeti.FrobeniusModuleCat.psi_smul`: `ψ (σ a • x) = a • ψ x`.
* `TauCeti.FrobeniusModuleCat.map_psi`: morphisms commute with `ψ`.
* `TauCeti.FrobeniusModuleCat.tensorUnit_psi_apply`: on the unit module, `ψ` is `r`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §9.5.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}
  (r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S)

/-- The operator `ψ` of a linearized Frobenius module `M` along a scalar `ψ` `r`: the additive
map `M → M`, linear over `S` acting through `σ` on the source, given by the tensor contraction
`s ⊗ m ↦ r s • m` after the inverse of the linearization. It sends `s • F m` to `r s • m`. -/
noncomputable def psi (M : FrobeniusModuleCat σ) :
    (ModuleCat.restrictScalars σ).obj M.carrier ⟶ M.carrier :=
  ModuleCat.linearizationPsi r M.linearization

variable (M : FrobeniusModuleCat σ)

/-- `ψ` is the operator `ψ` of the linearization of `M`, so the general results on
`ModuleCat.linearizationPsi` apply to it. -/
theorem psi_eq_linearizationPsi : M.psi r = ModuleCat.linearizationPsi r M.linearization :=
  (rfl)

/-- `ψ (s • F m) = r s • m`. -/
@[simp]
theorem psi_smul_frobenius (s : S) (m : M.carrier) : M.psi r (s • M.frobenius m) = r s • m :=
  -- `L (s ⊗ m) = s • F m`; `s ⊗ m` uses the module `S` over itself rather than its restriction of
  -- scalars along `σ`, so the two steps are chained with `trans` rather than rewritten.
  (congrArg _ (M.linearization_hom_tmul s m).symm).trans
    (ModuleCat.linearizationPsi_hom_tmul r M.linearization s m)

/-- `ψ (F m) = r 1 • m`. -/
@[simp]
theorem psi_frobenius (m : M.carrier) : M.psi r (M.frobenius m) = r (1 : S) • m := by
  simpa using M.psi_smul_frobenius r 1 m

/-- If `r 1 = 1`, then `ψ` is a left inverse of the Frobenius. -/
theorem leftInverse_psi_frobenius (h : r (1 : S) = 1) :
    Function.LeftInverse (M.psi r) M.frobenius := fun m ↦ by
  rw [psi_frobenius, h, one_smul]

/-- `ψ` is the unique map, linear over `S` acting through `σ` on the source, with
`ψ (s • F m) = r s • m`. -/
theorem eq_psi_iff (g : (ModuleCat.restrictScalars σ).obj M.carrier ⟶ M.carrier) :
    g = M.psi r ↔ ∀ (s : S) (m : M.carrier), g (s • M.frobenius m) = r s • m := by
  rw [psi, ModuleCat.eq_linearizationPsi_iff]
  -- `L (s ⊗ m) = s • F m`, with `s ⊗ m` in the module `S` over itself as in `psi_smul_frobenius`.
  exact forall₂_congr fun s m ↦ by rw [← M.linearization_hom_tmul s m]; rfl

/-- `ψ (σ a • x) = a • ψ x`. -/
@[simp]
theorem psi_smul (a : S) (x : M.carrier) : M.psi r (σ a • x) = a • M.psi r x :=
  ModuleCat.linearizationPsi_smul r M.linearization a x

/-- A morphism of linearized Frobenius modules commutes with `ψ`. -/
@[simp]
theorem map_psi {M N : FrobeniusModuleCat σ} (f : M ⟶ N) (x : M.carrier) :
    f.hom.f (M.psi r x) = N.psi r (f.hom.f x) :=
  (congrArg (fun g ↦ g x) (ModuleCat.restrictScalars_map_comp_linearizationPsi r
    M.linearization N.linearization f.hom.f f.hom.f
    (map_hom_f_comp_linearization_hom f))).symm

/-- On the unit module `S`, whose Frobenius is `σ`, the operator `ψ` is the scalar `ψ` `r`. -/
@[simp]
theorem tensorUnit_psi_apply (x : S) : (𝟙_ (FrobeniusModuleCat σ)).psi r x = r x := by
  have h := (𝟙_ (FrobeniusModuleCat σ)).psi_smul_frobenius r x (1 : S)
  rw [tensorUnit_frobenius_apply, map_one] at h
  -- The carrier of the unit is `S` acting on itself, so `x • 1` is `x * 1`; the scalar action is
  -- stated on the carrier rather than on `S`, so `mul_one` is applied through `congrArg`.
  exact (congrArg _ (mul_one x).symm).trans (h.trans (mul_one (r x)))

end TauCeti.FrobeniusModuleCat
