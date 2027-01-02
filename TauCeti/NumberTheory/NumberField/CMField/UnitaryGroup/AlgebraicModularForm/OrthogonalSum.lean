/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components

/-!
# Restricting algebraic modular forms to a summand

Let `V` and `V′` be hermitian spaces with adelic frames over a CM field, of signs `s` and `s′`, and
let `φ` be an algebraic modular form of coefficients `ρ` on the orthogonal sum `V ⊕ V′`. For a
finite adelic point `u` of the unitary group of `V′`, the function `g ↦ φ(diag(g, u))` is an
algebraic modular form on `V`, whose coefficients are the restriction of `ρ` along
`z ↦ diag(z, 1)`. Its scalar functions are the restrictions `h ↦ φ_L(diag(h, u))` of the scalar
functions of `φ`. When the matrix coefficients `z ↦ L(ρ(z) w)` are continuous, these restrictions
are therefore automorphic on `V`. They are the integrands of periods over a block subgroup.

## Main definitions and results

* `TauCeti.FramedHermitianSpace.restrictLeft`: the linear map `φ ↦ (g ↦ φ(diag(g, u)))` on
  coinduced functions.
* `TauCeti.FramedHermitianSpace.restrictLeft_mem_algebraicModularForms`,
  `TauCeti.FramedHermitianSpace.restrictLeft_mem_algebraicModularFormsOfLevel`: it preserves
  algebraic modular forms, and carries the level `(K, χ)` to its preimage under
  `g ↦ diag(g, 1)`.
* `TauCeti.FramedHermitianSpace.restrictLeftIntertwiner`: restriction of algebraic modular forms
  from `V ⊕ V′` to `V` along `h ↦ diag(h, u)`, followed by an intertwining map `f` and scaling by
  `c`, with pointwise evaluation `restrictLeftIntertwiner_apply` and level preservation
  `restrictLeftIntertwiner_mem_algebraicModularFormsOfLevel`.
* `TauCeti.FramedHermitianSpace.adelicFunction_restrictLeft`: the scalar functions of the
  restriction.
* `TauCeti.FramedHermitianSpace.isAutomorphicFunction_adelicFunction_sumHom`: for an algebraic
  modular form `φ` and a linear form `L` whose matrix coefficients `z ↦ L(ρ(z) w)` are continuous,
  `h ↦ φ_L(diag(h, u))` is automorphic on `V`.

## Attribution

Adapted from `New.Seesaw.isAutomorphic_algFormCoeff_blockEmb` in
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the coefficients are a Weyl module, the spaces are standard and definite,
and the second block has rank one.
-/

public section
noncomputable section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}
  (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E (Sum.elim s s')) W)

local notation "Gf" => finiteAdelicUnitaryGroup E
local notation "diagInf" => infiniteAdelicUnitaryGroup.sumHom E s s'
local notation "diagFin" => finiteAdelicUnitaryGroup.sumHom E ι κ
-- the restriction of `ρ` along `z ↦ diag(z, 1)`
local notation "ρ₁" => MonoidHom.comp ρ (MonoidHom.comp diagInf (MonoidHom.inl _ _))

/-- **Restriction to a summand.** For a finite adelic point `u` of the unitary group of `V′`, the
linear map sending a coinduced function `φ` on `V ⊕ V′` to the coinduced function
`g ↦ φ(diag(g, u))` on `V`, for the restriction of the coefficients along `z ↦ diag(z, 1)`. -/
def restrictLeft (u : Gf κ) :
    coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ) →ₗ[A]
      coindV V.finiteRationalEmbedding (V.coefficientRep ρ₁) :=
  ((LinearMap.funLeft A W fun g : Gf ι ↦ diagFin (g, u)).comp (Submodule.subtype _)).codRestrict _
    fun φ ↦ by
      refine (V.mem_coindV_finiteRationalEmbedding_iff _).2 fun γ hγ g ↦ ?_
      -- `diag(γ, 1)` is a rational point of `V ⊕ V′`.
      have hγ' : sumHom E s s' (γ, 1) ∈ (V.sum V').rationalPoints :=
        map_sumHom_prod_rationalPoints_le V V' (Subgroup.mem_map_of_mem _ ⟨hγ, one_mem _⟩)
      have h := ((V.sum V').mem_coindV_finiteRationalEmbedding_iff ρ).1 φ.property _ hγ'
        (diagFin (g, u))
      simpa [← map_mul] using h

/-- The restriction of `φ` to a summand is `g ↦ φ(diag(g, u))`. -/
@[simp]
theorem restrictLeft_apply (u : Gf κ)
    (φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ)) (g : Gf ι) :
    (V.restrictLeft V' ρ u φ).val g = φ.val (diagFin (g, u)) := by
  simp [restrictLeft, LinearMap.funLeft_apply]

variable {ρ}

/-- Right translation by `k` on the restriction is right translation by `diag(k, 1)`. -/
theorem restrictLeft_apply_mul (u : Gf κ)
    (φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ)) (g k : Gf ι) :
    (V.restrictLeft V' ρ u φ).val (g * k) = φ.val (diagFin (g, u) * diagFin (k, 1)) := by
  rw [restrictLeft_apply, ← map_mul, Prod.mk_mul_mk, mul_one]

/-- **The restriction of an algebraic modular form to a summand is an algebraic modular form.** -/
theorem restrictLeft_mem_algebraicModularForms (u : Gf κ)
    {φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ)}
    (hφ : φ ∈ (V.sum V').algebraicModularForms ρ) :
    V.restrictLeft V' ρ u φ ∈ V.algebraicModularForms ρ₁ := by
  obtain ⟨U, hU⟩ := ((V.sum V').mem_algebraicModularForms_iff ρ).1 hφ
  have h_cont : Continuous (MonoidHom.comp diagFin (MonoidHom.inl (Gf ι) (Gf κ))) :=
    finiteAdelicUnitaryGroup.continuous_sumHom.comp (continuous_id.prodMk continuous_const)
  refine (V.mem_algebraicModularForms_iff _).2 ⟨U.comap _ h_cont, fun k hk g ↦ ?_⟩
  have hk' : diagFin (k, 1) ∈ U := by simpa using hk
  rw [restrictLeft_apply_mul, restrictLeft_apply, hU _ hk']

/-- The restriction to a summand of a form of level `(K, χ)` has the level `J` of the `k` with
`diag(k, 1) ∈ K`, and the character `k ↦ χ(diag(k, 1))` of `J`. -/
theorem restrictLeft_mem_algebraicModularFormsOfLevel (u : Gf κ) {K : Subgroup (Gf (ι ⊕ κ))}
    {χ : K →* A} {φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ)}
    (hφ : φ ∈ (V.sum V').algebraicModularFormsOfLevel ρ K χ) :
    V.restrictLeft V' ρ u φ ∈ V.algebraicModularFormsOfLevel ρ₁
      (K.comap (MonoidHom.comp diagFin (MonoidHom.inl _ _)))
      (χ.comp ((MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K)) := by
  rw [mem_algebraicModularFormsOfLevel_iff] at hφ ⊢
  refine ⟨V.restrictLeft_mem_algebraicModularForms V' u hφ.1, fun k g ↦ ?_⟩
  have hk : diagFin ((k : Gf ι), 1) ∈ K := by simpa using Subgroup.mem_comap.1 k.property
  have hk' : (MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K k = ⟨_, hk⟩ :=
    Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
  rw [restrictLeft_apply_mul, restrictLeft_apply, MonoidHom.comp_apply, hk',
    ← hφ.2 ⟨_, hk⟩ (diagFin (g, u))]

/-- **Restriction of algebraic modular forms through an intertwiner.** Given an intertwining map
`f` from `z ↦ ρ(diag(z, 1))` to `π`, a finite adelic point `u` of `U(V′)` and a scalar `c`, the
linear map sending an algebraic modular form `ψ` on `V ⊕ V′` of coefficients `ρ` to the algebraic
modular form `h ↦ c • f(ψ(diag(h, u)))` on `V` of coefficients `π`. -/
def restrictLeftIntertwiner {W₀ : Type*} [AddCommMonoid W₀] [Module A W₀]
    {π : Representation A (infiniteAdelicUnitaryGroup E s) W₀}
    (f : Representation.IntertwiningMap ρ₁ π) (u : Gf κ) (c : A) :
    ((V.sum V').algebraicModularForms ρ).toSubmodule →ₗ[A]
      (V.algebraicModularForms π).toSubmodule :=
  c • ((V.algebraicModularFormsMap f).toLinearMap ∘ₗ
    (V.restrictLeft V' ρ u).restrict fun _ hψ ↦ V.restrictLeft_mem_algebraicModularForms V' u hψ)

/-- Pointwise evaluation of `restrictLeftIntertwiner`:
`(restrictLeftIntertwiner f u c ψ)(h) = c • f(ψ(diag(h, u)))`. -/
@[simp]
theorem restrictLeftIntertwiner_apply {W₀ : Type*} [AddCommMonoid W₀] [Module A W₀]
    {π : Representation A (infiniteAdelicUnitaryGroup E s) W₀}
    (f : Representation.IntertwiningMap ρ₁ π) (u : Gf κ) (c : A)
    (ψ : ((V.sum V').algebraicModularForms ρ).toSubmodule) (h : Gf ι) :
    (V.restrictLeftIntertwiner V' f u c ψ).val.val h = c • f (ψ.val.val (diagFin (h, u))) := by
  simp [restrictLeftIntertwiner, algebraicModularFormsMap_apply_val]

/-- `restrictLeftIntertwiner` preserves levels: if `ψ` has level `(K, χ)`, then
`V.restrictLeftIntertwiner V' f u c ψ` has the level `J` of the `k` with `diag(k, 1) ∈ K` and the
character `k ↦ χ(diag(k, 1))` of `J`. -/
theorem restrictLeftIntertwiner_mem_algebraicModularFormsOfLevel
    {W₀ : Type*} [AddCommMonoid W₀] [Module A W₀]
    {π : Representation A (infiniteAdelicUnitaryGroup E s) W₀}
    (f : Representation.IntertwiningMap ρ₁ π) (u : Gf κ) (c : A) {K : Subgroup (Gf (ι ⊕ κ))}
    {χ : K →* A} {ψ : ((V.sum V').algebraicModularForms ρ).toSubmodule}
    (hψ : ψ.val ∈ (V.sum V').algebraicModularFormsOfLevel ρ K χ) :
    (V.restrictLeftIntertwiner V' f u c ψ).val ∈
      V.algebraicModularFormsOfLevel π
        (K.comap (MonoidHom.comp diagFin (MonoidHom.inl _ _)))
        (χ.comp ((MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K)) := by
  rw [mem_algebraicModularFormsOfLevel_iff] at hψ ⊢
  refine ⟨(V.restrictLeftIntertwiner V' f u c ψ).property, fun k g ↦ ?_⟩
  have hk : diagFin ((k : Gf ι), 1) ∈ K := by simpa using Subgroup.mem_comap.1 k.property
  have hk' : (MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K k = ⟨_, hk⟩ :=
    Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
  rw [restrictLeftIntertwiner_apply, restrictLeftIntertwiner_apply,
    show diagFin (g * k, u) = diagFin (g, u) * diagFin (k, 1) by
      rw [← map_mul, Prod.mk_mul_mk, mul_one],
    hψ.2 ⟨_, hk⟩ (diagFin (g, u)), map_smul, smul_comm, MonoidHom.comp_apply, hk']

/-- **The scalar functions of the restriction**: `(φ|_V)_L(h) = φ_L(diag(h, u))`. -/
theorem adelicFunction_restrictLeft (L : W →ₗ[A] A) (u : Gf κ)
    (φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ))
    (h : adelicUnitaryGroup E s) :
    adelicFunction ρ₁ L (V.restrictLeft V' ρ u φ).val h =
      adelicFunction ρ L φ.val (sumHom E s s' (h, ofFinite E s' u)) := by
  simp only [adelicFunction_apply, restrictLeft_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
    infinitePart_sumHom, finitePart_sumHom, infinitePart_ofFinite, finitePart_ofFinite, ← map_inv,
    Prod.inv_mk, inv_one]

/-- **The scalar functions of an algebraic modular form restrict to automorphic functions.** If
`φ` is an algebraic modular form on `V ⊕ V′` and the matrix coefficients `z ↦ L(ρ(z) w)` are
continuous, then `h ↦ φ_L(diag(h, u))` is automorphic on `V` for every finite adelic point `u` of
the unitary group of `V′`. -/
theorem isAutomorphicFunction_adelicFunction_sumHom [TopologicalSpace A] {L : W →ₗ[A] A}
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w)) (u : Gf κ)
    {φ : coindV (V.sum V').finiteRationalEmbedding ((V.sum V').coefficientRep ρ)}
    (hφ : φ ∈ (V.sum V').algebraicModularForms ρ) :
    V.IsAutomorphicFunction fun h ↦
      adelicFunction ρ L φ.val (sumHom E s s' (h, ofFinite E s' u)) := by
  simp only [← adelicFunction_restrictLeft]
  exact V.isAutomorphicFunction_adelicFunction
    (fun w ↦ (hL w).comp (infiniteAdelicUnitaryGroup.continuous_sumHom.comp
      (continuous_id.prodMk continuous_const)))
    (V.restrictLeft_mem_algebraicModularForms V' u hφ)

end TauCeti.FramedHermitianSpace
