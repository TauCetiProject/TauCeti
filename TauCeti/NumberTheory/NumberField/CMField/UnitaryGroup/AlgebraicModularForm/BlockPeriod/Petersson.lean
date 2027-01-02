/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.BlockPeriod.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ToAlgebraicModularForm

/-!
# Petersson period of a restricted algebraic modular form

Let `V` be a framed hermitian space over a CM field whose archimedean group `G_∞(V)` and finite
adelic quotient `G_f(V) ⧸ Γ_{V,f}` are compact, and let `V′` be any framed hermitian space. Given
an intertwining map `f` from `z ↦ ρ(diag(z, 1))` to a finite-dimensional strongly continuous
irreducible unitary complex representation `π` of `G_∞(V)` of dimension `d`, a finite adelic point
`u` of `U(V′)` and a scalar `c`, restricting an algebraic modular form `ψ` on `V ⊕ V′` along
`h ↦ diag(h, u)`, postcomposing with `f` and scaling by `c`
(`TauCeti.FramedHermitianSpace.restrictLeftIntertwiner`) gives an algebraic modular form on `V`,
and reading its scalar coefficient at a unit vector `v` gives a form `restrictLeftForm` of type
`d ⟪v, π(·) v⟫` on `V`.

When `V` is definite (all signs `1`), `ρ` is a finite-dimensional complex representation whose
restriction `z ↦ ρ(diag(z, 1))` is strongly continuous, `f` has multiplicity one (every
intertwiner from `z ↦ ρ(diag(z, 1))` to `π` is a scalar multiple of `f`), and `c ≠ 0`, for every
linear form `ℓ` on the coefficients of `ρ` there is a constant `C ∈ ℂ`, independent of `x`, `ψ`
and `u`, such that for every form `x` of type `d ⟪v, π(·) v⟫` on `V`, every algebraic modular form
`ψ` on `V ⊕ V′` and every `u ∈ G_f(V′)`,

  `∫_{Γ_V \ G(V)} ψ_ℓ(diag(h, u)) * star (x h) dh = C * ⟨x, restrictLeftForm ψ⟩`,

the Petersson product being taken over `Γ_V \ G(V)` with `G_∞(V)` of volume one. The left side is
evaluated as a class integral by
`TauCeti.FramedHermitianSpace.exists_integral_mul_adelicFunction_sumHom_eq_classIntegral`, and
the right side by `TauCeti.FramedHermitianSpace.petersson_adelicFunction_eq_classIntegral`.

## Main definitions

* `TauCeti.FramedHermitianSpace.restrictLeftForm`: the restriction `restrictLeftIntertwiner` read
  as a form of type `d ⟪v, π(·) v⟫` on `V` when `G_∞(V)` and `G_f(V) ⧸ Γ_{V,f}` are compact.

## Main results

* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm_restrictLeftForm`,
  `TauCeti.FramedHermitianSpace.coe_restrictLeftForm`: characterisation of `restrictLeftForm`
  under `toAlgebraicModularForm` and as a scalar coefficient.
* `TauCeti.FramedHermitianSpace.exists_integral_mul_star_eq_mul_petersson_restrictLeftForm`: the
  block period against `star x` is a constant multiple of the Petersson product of `x` with
  `restrictLeftForm ψ`.

## Attribution

Adapted from `New.Data.restrictToFormY`, `New.Data.lowerChain_eq_of_lowerChainUpTo_eq` and
`New.Data.exists_integral_eq_mul_inner_restrictToFormY` in
`src/New/UpperBound/Seesaw/SeesawIdentity.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the spaces are the terminal spaces `Y_m` and `X_m` of the theta chain and
the intertwiner is the branching map of Weyl modules; here `V` is any definite space (or any space
with compact `G_∞(V)` and `G_f(V) ⧸ Γ_{V,f}` for `restrictLeftForm`), `V′` is any framed hermitian
space, and `f` is any multiplicity-one intertwiner.
-/

public section
noncomputable section

open MeasureTheory Measure Module NumberField Representation
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

section Compact

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}
  (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
  [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints)]
  {W W₀ : Type*} [AddCommMonoid W] [Module ℂ W]
  [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [FiniteDimensional ℂ W₀]

local notation "H" => infiniteAdelicUnitaryGroup E s
local notation "diagInf" => infiniteAdelicUnitaryGroup.sumHom E s s'

/-- **Restriction to forms of a type.** When `G_∞(V)` and `G_f(V) ⧸ Γ_{V,f}` are compact, the
restriction `V.restrictLeftIntertwiner V' f u c` from algebraic modular forms on `V ⊕ V′` to
algebraic modular forms on `V`, read as forms of type `d ⟪v, π(·) v⟫` via
`formsOfTypeEquivAlgebraicModularForms`. -/
def restrictLeftForm
    {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim s s')) W}
    {π : ContRepresentation ℂ H W₀} (hπ : ∀ w, Continuous fun z ↦ π z w)
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) {v : W₀} (hv : ‖v‖ = 1)
    (f : Representation.IntertwiningMap
      (ρ.comp (MonoidHom.comp diagInf (MonoidHom.inl _ _))) π.toRepresentation)
    (u : finiteAdelicUnitaryGroup E κ) (c : ℂ) :
    ((V.sum V').algebraicModularForms ρ).toSubmodule →ₗ[ℂ]
      (V.formsOfType (haarProb H) (fun z ↦ (finrank ℂ W₀ : ℂ) * ⟪v, π z v⟫_ℂ)).toSubmodule :=
  (V.formsOfTypeEquivAlgebraicModularForms hπ hu hi hv).symm.toLinearMap ∘ₗ
    V.restrictLeftIntertwiner V' f u c

/-- `toAlgebraicModularForm` recovers `restrictLeftIntertwiner` from `restrictLeftForm`. -/
@[simp]
theorem toAlgebraicModularForm_restrictLeftForm
    {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim s s')) W}
    {π : ContRepresentation ℂ H W₀} (hπ : ∀ w, Continuous fun z ↦ π z w)
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) {v : W₀} (hv : ‖v‖ = 1)
    (f : Representation.IntertwiningMap
      (ρ.comp (MonoidHom.comp diagInf (MonoidHom.inl _ _))) π.toRepresentation)
    (u : finiteAdelicUnitaryGroup E κ) (c : ℂ)
    (ψ : ((V.sum V').algebraicModularForms ρ).toSubmodule) :
    V.toAlgebraicModularForm hπ hu hi hv (V.restrictLeftForm V' hπ hu hi hv f u c ψ) =
      V.restrictLeftIntertwiner V' f u c ψ := by
  simp [restrictLeftForm]

/-- The underlying function of `restrictLeftForm` is the scalar coefficient of
`restrictLeftIntertwiner` at `v`. -/
@[simp]
theorem coe_restrictLeftForm
    {ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim s s')) W}
    {π : ContRepresentation ℂ H W₀} (hπ : ∀ w, Continuous fun z ↦ π z w)
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) {v : W₀} (hv : ‖v‖ = 1)
    (f : Representation.IntertwiningMap
      (ρ.comp (MonoidHom.comp diagInf (MonoidHom.inl _ _))) π.toRepresentation)
    (u : finiteAdelicUnitaryGroup E κ) (c : ℂ)
    (ψ : ((V.sum V').algebraicModularForms ρ).toSubmodule) :
    ⇑(V.restrictLeftForm V' hπ hu hi hv f u c ψ).val =
      V.scalarCoefficient π v (V.restrictLeftIntertwiner V' f u c ψ) := by
  simp [restrictLeftForm]

end Compact

section Definite

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s' : κ → ℤˣ}
  (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (V' : FramedHermitianSpace E s')
  {W W₀ : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [FiniteDimensional ℂ W₀]

local notation "H" => infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "G" => adelicUnitaryGroup E (1 : ι → ℤˣ)
local notation "K₀" => integralAdelicUnitaryGroup E ι
local notation "quotHaar" => V.rationalPoints.cutoffMeasure (prodHaar E 1 (haarProb H))
local notation "diagInf" => infiniteAdelicUnitaryGroup.sumHom E (1 : ι → ℤˣ) s'
local notation "diagFin" => finiteAdelicUnitaryGroup.sumHom E ι κ

/-- **Petersson period of a restricted form.** Let `ρ` be a finite-dimensional complex
representation of `G_∞(V ⊕ V′)` on `W` whose restriction `z ↦ ρ(diag(z, 1))` is strongly
continuous, `π` a finite-dimensional strongly continuous irreducible unitary representation of
`G_∞(V)` on `W₀`, `v ∈ W₀` a unit vector, and `f` a multiplicity-one intertwiner from
`z ↦ ρ(diag(z, 1))` to `π`. For a linear form `ℓ` on `W` and a nonzero scalar `c ∈ ℂ`, there is
`C ∈ ℂ` such that for every form `x` of type `d ⟪v, π(·) v⟫` on `V`, every algebraic modular form
`ψ` of coefficients `ρ` on `V ⊕ V′` and every `u ∈ G_f(V′)`,
`∫_{Γ_V \ G(V)} ψ_ℓ(diag(h, u)) * star (x h) dh = C * ⟨x, restrictLeftForm ψ⟩`. -/
theorem exists_integral_mul_star_eq_mul_petersson_restrictLeftForm
    (ρ : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim (1 : ι → ℤˣ) s')) W)
    (hρ : ∀ w, Continuous fun z : H ↦ ρ (diagInf (z, 1)) w)
    (π : ContRepresentation ℂ H W₀) (hπ : ∀ w, Continuous fun z ↦ π z w)
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) {v : W₀} (hv : ‖v‖ = 1)
    (f : Representation.IntertwiningMap
      (ρ.toRepresentation.comp (MonoidHom.comp diagInf (MonoidHom.inl _ _)))
      π.toRepresentation)
    (hf : ∀ T : W →ₗ[ℂ] W₀, (∀ z w, T (ρ (diagInf (z, 1)) w) = π z (T w)) →
      ∃ C : ℂ, T = C • f.toLinearMap)
    {c : ℂ} (hc : c ≠ 0) (ℓ : W →ₗ[ℂ] ℂ) :
    ∃ C : ℂ, ∀ (x : (V.formsOfType (haarProb H)
        (fun z ↦ (finrank ℂ W₀ : ℂ) * ⟪v, π z v⟫_ℂ)).toSubmodule)
      (ψ : ((V.sum V').algebraicModularForms ρ.toRepresentation).toSubmodule)
      (u : finiteAdelicUnitaryGroup E κ),
      ∫ h, adelicFunction ρ.toRepresentation ℓ ψ.val.val
          (sumHom E 1 s' (h, ofFinite E s' u)) * star (x.val h) ∂quotHaar =
        C * petersson quotHaar x.val (V.restrictLeftForm V' hπ hu hi hv f u c ψ).val := by
  obtain ⟨C₀, hC₀⟩ := V.exists_integral_mul_adelicFunction_sumHom_eq_classIntegral V' ρ hρ π hπ
    hf ℓ v
  refine ⟨C₀ * finrank ℂ W₀ * c⁻¹, fun x ψ u ↦ ?_⟩
  let xAlg := V.toAlgebraicModularForm hπ hu hi hv x
  have hx_eq : ⇑x.val = V.scalarCoefficient π v xAlg :=
    (V.scalarCoefficient_toAlgebraicModularForm hπ hu hi hv x).symm
  -- Write `star (x h)` as `⟪xAlg(h_f), π(h_∞) v⟫`, matching `exists_integral_mul_...`.
  have hx_star (g : G) : star (x.val g) =
      (innerSL ℂ (xAlg.val.val (finitePart E 1 g))).toLinearMap (π (infinitePart E 1 g) v) := by
    rw [hx_eq, scalarCoefficient_apply, π.adelicFunction_innerSL_apply hu, Complex.star_def,
      inner_conj_symm]
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  obtain ⟨J, hJ⟩ := x.val.exists_openSubgroup
  have hΦ : V.IsAutomorphicFunction (fun g ↦ star (x.val g)) :=
    x.val.isAutomorphicFunction.map continuous_star
  have hK₀ : IsUnitaryLevel (K₀ : Subgroup Gf) := isUnitaryLevel_integralAdelicUnitaryGroup E ι
  have h_left : ∫ h, adelicFunction ρ.toRepresentation ℓ ψ.val.val
        (sumHom E 1 s' (h, ofFinite E s' u)) * star (x.val h) ∂quotHaar =
      C₀ * classIntegral V.finiteRationalPoints K₀
        fun g ↦ ⟪xAlg.val.val g, f (ψ.val.val (diagFin (g, u)))⟫_ℂ := by
    simp_rw [mul_comm (adelicFunction _ _ _ _) (star _)]
    have h := hC₀ ψ.property u hΦ (L := fun g ↦ (innerSL ℂ (xAlg.val.val g)).toLinearMap)
      hx_star J.isOpen (fun g k hk ↦ congrArg star (hJ k hk g)) hK₀
    simpa only [Subgroup.relIndex_self, Nat.cast_one, div_one, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, IntertwiningMap.coe_toLinearMap] using h
  -- Evaluate the Petersson product of `x` with `restrictLeftForm ψ` as a class integral.
  have h_right : petersson quotHaar x.val (V.restrictLeftForm V' hπ hu hi hv f u c ψ).val =
      (finrank ℂ W₀ : ℂ)⁻¹ * c * classIntegral V.finiteRationalPoints K₀
        fun g ↦ ⟪xAlg.val.val g, f (ψ.val.val (diagFin (g, u)))⟫_ℂ := by
    rw [hx_eq, V.coe_restrictLeftForm V' hπ hu hi hv f u c ψ, scalarCoefficient_apply,
      scalarCoefficient_apply, V.petersson_adelicFunction_eq_classIntegral π hπ hu hi v v
        xAlg.property (V.restrictLeftIntertwiner V' f u c ψ).property hK₀]
    have h_fun : (fun g ↦ ⟪xAlg.val.val g, (V.restrictLeftIntertwiner V' f u c ψ).val.val g⟫_ℂ) =
        c • fun g ↦ ⟪xAlg.val.val g, f (ψ.val.val (diagFin (g, u)))⟫_ℂ := by
      ext g
      simp only [restrictLeftIntertwiner_apply, inner_smul_right, Pi.smul_apply, smul_eq_mul]
    rw [h_fun, classIntegral_smul, smul_eq_mul, inner_self_eq_norm_sq_to_K, hv,
      Subgroup.relIndex_self]
    simp only [one_pow, RCLike.ofReal_one, Nat.cast_one, mul_one, one_div]
    ring
  have hd : (finrank ℂ W₀ : ℂ) ≠ 0 := Representation.IsIrreducible.natCast_finrank_ne_zero hi
  rw [h_left, h_right]
  field_simp

end Definite

end TauCeti.FramedHermitianSpace
