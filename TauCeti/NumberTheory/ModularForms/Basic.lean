/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.GroupTheory.Index.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Modular-forms basics: extensions of Mathlib's API

Small generic lemmas extending `Mathlib/NumberTheory/ModularForms/Basic.lean` and its slash
actions: the conjugation `σ` is trivial on `SL(2, ℤ)`-matrices — a special case of
`UpperHalfPlane.σ_eq_refl_of_det_pos`, which lives with `σ` itself in
`TauCeti/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean` — the `CuspForm`
cast equation Mathlib does not yet provide (`CuspForm.mcast_apply`), and the weight-`k`
slash action of `-I` (`ModularForm.slash_neg_one`), the source of every parity constraint on
weights and nebentypus characters.

It also records how modular and cusp forms move between two nested groups `Γ' ≤ Γ`. Shrinking
the group is unconditional (Mathlib's `ModularForm.restrict` and `CuspForm.restrict`): slash
invariance restricts, and every cusp of `Γ'` is a cusp of `Γ` (`IsCusp.mono`), so the
boundedness conditions restrict as well.
Enlarging it is not: a `Γ'`-form which happens to be `Γ`-slash invariant is bounded only at the
cusps of `Γ'`, so one needs to know that `Γ` has no further cusps, which
`ModularForm.ofSlashInvariant` takes as its hypothesis. Two arithmetic groups always satisfy it
(`Subgroup.IsArithmetic.isCusp_of_isCusp`: both have the cusps of `SL(2, ℤ)`). Under it the two
constructions are mutually inverse: the image of `M_k(Γ) → M_k(Γ')` is exactly the
`Γ`-invariant part of `M_k(Γ')` (`ModularForm.mem_range_restrictₗ_iff`).
Mathlib's trace enlarges the group by summing translates over coset representatives. When every
element of `Γ` is a product of an element of `Γ' ≤ Γ` and one of `𝒢`, the cosets of `𝒢` in `Γ`
and in `Γ'` correspond, so the trace from `𝒢` to `Γ`, restricted to `Γ'`, is the trace from `𝒢`
to `Γ'` (`CuspForm.restrict_trace`). This is how forms for two non-nested groups are compared.

Translation by a positive-determinant matrix is packaged as the linear map
`ModularForm.translateₗ`. General `GL₂(ℝ)` translation is only semilinear because a
negative-determinant matrix applies complex conjugation, whereas a positive-determinant matrix
acts `ℂ`-linearly.

The first group of lemmas was split out of the diamond-operator development ported from the
AINTLIB `LeanModularForms` project
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

## Main definitions

* `CuspForm.restrictₗ`: Mathlib's restriction `CuspForm.restrict` to a subgroup `Γ' ≤ Γ`,
  bundled as a linear map in the same way as Mathlib's `ModularForm.restrictₗ`.
* `ModularForm.ofSlashInvariant`, `CuspForm.ofSlashInvariant`: a `Γ'`-form which is slash
  invariant under a group `Γ` all of whose cusps are cusps of `Γ'`, read as a form for `Γ`.
* `CuspForm.normalizerSlashₗ`: the cusp-form counterpart of the normalizer slash.
* `CuspForm.translateₗ`: translation as a complex-linear map on cusp forms.
* `ModularForm.normalizerSlashₗ`: slash by a positive-determinant normalizer as an endomorphism.
* `ModularForm.translateₗ`: translation by a positive-determinant element of `GL₂(ℝ)` as a
  `ℂ`-linear map.

## Main results

* `Matrix.SpecialLinearGroup.slash_mapGL_inv_apply_smul`: the slash by `s⁻¹ ∈ SL(2, ℝ)`, read
  at `s • τ`, is `denom s τ ^ k * f τ`.
* `MDifferentiableAt.slash` and `TauCeti.mdifferentiableAt_smul_of_slash`: for
  `g : GL (Fin 2) ℝ`, holomorphy of `f` at `g • z` gives holomorphy of `f ∣[k] g` at `z`,
  and conversely.
* `ModularForm.slash_comp_ofComplex_eventuallyEq`: for `det g > 0`, read through
  `UpperHalfPlane.ofComplex`, the slash `f ∣[k] g` is locally the automorphy factor times
  `f ∘ ofComplex` composed with the Möbius transformation.
* `ModularFormClass.eq_zero_of_slash_eqOn_zero`: the identity theorem, a modular form whose slash
  vanishes on a nonempty open subset of the upper half-plane is zero.
* `ModularForm.slash_scalar`: a real scalar matrix acts by its scalar to the power `k - 2`
  under the weight-`k` slash action.
* `ModularForm.slash_upperTriangular_eq`: the slash action of a positive-determinant real
  upper-triangular matrix on an arbitrary function.
* `SlashAction.slash_eq_of_rightCoset_eq`: slashing a `H₁`-invariant element by `x` depends
  only on the right coset `H₁ x`, for any slash action.
* `SlashAction.finite_range_slash_iff`: finitely many translates means invariance under a subgroup
  of finite index.
* `SlashInvariantFormClass.SL_slash_eq`: a form invariant under the image of `Γ ≤ SL(2, ℤ)`
  is fixed by the slash action of every element of `Γ`.
* `SlashInvariantForm.slash_action_eqn_of_det_pos`: the transformation law
  `f (γ • τ) = |det γ| ^ (1 - k) * denom γ τ ^ k * f τ` for `γ` of positive determinant,
  generalising Mathlib's `slash_action_eqn''`, which assumes `det γ = 1`.
* `slash_zpow_eq_self_of_slash_eq`, `slash_zpow_mul_mul_zpow_eq_smul`: slash
  invariance passes to integer powers, and an eigenvalue law survives multiplication on both
  sides by powers of an invariance.
* `TauCeti.ModularForm.SL_slash_neg`, `TauCeti.ModularForm.SL_slash_zpow_eq_self_of_slash_eq`:
  for `A ∈ SL(2, ℤ)`, `f ∣[k] (-A) = (-1)^k • f ∣[k] A`, and invariance under `A` passes to
  every integer power of `A`.
* `TauCeti.ModularForm.SL_slash_zero_aeval`: weight-zero slashing commutes with evaluating a
  polynomial in a function.
* `TauCeti.ModularForm.eq_neg_one_zpow_of_slash_neg_one_eq_smul`: if `-1` acts on a nonzero
  function by a scalar in weight `k`, that scalar is `(-1)^k`.
* `TauCeti.ModularForm.eq_zero_of_slash_neg_one_eq`: in odd weight, a function invariant under the
  slash action of `-1` vanishes.
* `TauCeti.ModularForm.slash_eq_zpow_signIndicator_smul`: a `Γ`-invariant function of weight `k`
  transforms under `±Γ` by the `k`-th power of the sign character of `Γ` in `±Γ`.
* `TauCeti.ModularForm.sum_slash_out_inv_slash_eq_self`: the trace to level one, the sum of the
  slashes of a `Γ`-invariant function over the cosets of `Γ` in `SL(2, ℤ)`, is invariant under
  `SL(2, ℤ)`.
* `TauCeti.ModularForm.SL_slash_S_slash_S`: `(f ∣[k] S) ∣[k] S = (-1)^k • f`, the action of
  `S² = -I`.
* `Subgroup.IsArithmetic.isCusp_of_isCusp`: any two arithmetic groups have the same cusps.
* `TauCeti.ModularForm.eq_zero_of_eq_const`: a constant slash-invariant form of nonzero weight
  vanishes when its group has finite-index intersection with the modular group.
* `ModularForm.mem_range_restrictₗ_iff`, `CuspForm.mem_range_restrictₗ_iff`: for `Γ' ≤ Γ` with every
  cusp of `Γ` a cusp of `Γ'`, a form for `Γ'` extends to `Γ` exactly when it is `Γ`-slash
  invariant.
* `SlashInvariantForm.restrict_trace`, `ModularForm.restrict_trace`, `CuspForm.restrict_trace`:
  when every element of `Γ` factors as an element of `Γ' ≤ Γ` times an element of `𝒢`, the trace
  from `𝒢` to `Γ` restricts to the trace from `𝒢` to `Γ'`.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane

open scoped Manifold MatrixGroups ModularForm Pointwise

/-- **Every element of `𝒮ℒ` has positive determinant**: it is the image of a matrix of
determinant `1`.

This is the hypothesis the positive-determinant slash lemmas take — `σ_eq_refl_of_det_pos` just
below, and `orderOfVanishingAt_slash` / `orderOfVanishingAt_smul` in
`TauCeti.NumberTheory.ModularForms.Order.OfVanishing` — and every modular call site discharges
it the same way. Keying it on membership in `𝒮ℒ` rather than on
`Matrix.SpecialLinearGroup.mapGL` covers both shapes the call sites come in: a direct image
`mapGL ℝ γ` (via `MonoidHom.mem_range.mpr ⟨γ, rfl⟩`) and an element of the image of a subgroup
`Γ ≤ SL(2, ℤ)` (via `Subgroup.map_le_range`). -/
theorem det_pos_of_mem_slGL {g : GL (Fin 2) ℝ} (hg : g ∈ 𝒮ℒ) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  obtain ⟨γ, rfl⟩ := hg
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
  exact one_pos

/-- The slash-action conjugation `σ` is the identity for matrices coming from
`SL₂(ℤ)`: their determinant is `1 > 0`, so the `σ` branch picks `ContinuousAlgEquiv.refl ℝ ℂ`.

This keeps `@[simp]` even though `UpperHalfPlane.σ_eq_refl_of_det_pos` is also `@[simp]`: that
one is conditional, and `simp` cannot discharge `0 < (↑(mapGL ℝ s)).det` on its own — the
determinant of a mapped `SL(2, ℤ)` matrix reduces through `GeneralLinearGroup.det`, not through
`Matrix.det` of the entrywise map. So the two do not overlap in practice. -/
@[simp]
lemma σ_mapGL_real_eq_refl (s : SL(2, ℤ)) :
    UpperHalfPlane.σ (mapGL ℝ s) = ContinuousAlgEquiv.refl ℝ ℂ :=
  σ_eq_refl_of_det_pos (det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨s, rfl⟩))

/-! ### Slash invariance under a fixed matrix

Ported from the AINTLIB `LeanModularForms` project (Chris Birkbeck), Apache-2.0, file
`LeanModularForms/Eigenforms/ConductorTheorem.lean` at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`
(<https://github.com/CBirkbeck/AINTLIB>): `slash_T_zpow_eq_self_of_slash_T_eq` (:176) and
`conductor_slash_T_conj_eq` (:186). The source states both for powers of `ModularGroup.T` in
`SL(2, ℤ)`; they are recorded here for `GL (Fin 2) ℝ`, which is all their proofs use. -/

/-- The weight-`k` slash action read as a `MulAction` of the opposite group, so that the
generic fixed-point API applies to it. Slashing is a *right* action — `SlashAction.slash_mul`
reverses the order — hence the `ᵐᵒᵖ`. The weight is a parameter rather than a constant, so
this is a `def` introduced by `let` at its one use site rather than an instance. -/
@[instance_reducible]
private noncomputable def slashMulAction (k : ℤ) : MulAction (GL (Fin 2) ℝ)ᵐᵒᵖ (ℍ → ℂ) where
  smul A f := f ∣[k] A.unop
  one_smul f := SlashAction.slash_one k f
  mul_smul A B f := SlashAction.slash_mul k B.unop A.unop f

/-- **Slash invariance passes to every integer power.** If `f ∣[k] A = f` then
`f ∣[k] A ^ j = f` for every `j : ℤ`: `f` is a fixed point of the slash action of `A`, and
`MulAction.mem_fixedBy_zpow` carries a fixed point along every integer power. -/
lemma slash_zpow_eq_self_of_slash_eq (k : ℤ) (f : ℍ → ℂ) {A : GL (Fin 2) ℝ}
    (hf : f ∣[k] A = f) (j : ℤ) : f ∣[k] (A ^ j) = f := by
  let _inst := slashMulAction k
  exact MulAction.mem_fixedBy_zpow (g := MulOpposite.op A) hf j

/-- **An eigenvalue law survives multiplication on both sides by powers of an invariance.** If
`f` is fixed by `δ` and slashing by `γ` multiplies it by `z`, then slashing by
`δ ^ i * γ * δ ^ j` does too, for independent `i` and `j` — this is a conjugation only in the
special case `j = -i`.

Nothing is asked of `γ` beyond that law. The determinant hypothesis on `δ` is exactly what
keeps `σ` out of the conclusion: `σ` is then trivial on every power of `δ`, so the scalar `z`
passes through the outer slash unconjugated. For `δ` in the image of `SL(2, ℤ)` that
hypothesis is `det_pos_of_mem_slGL`.

The level-lowering step of the conductor theorem is the case `δ = T`, with `γ` the conjugate
`conjScale l γ' c` supplied by the `T`-factorisation of `Γ₀(N / l)`. -/
lemma slash_zpow_mul_mul_zpow_eq_smul (k : ℤ) (f : ℍ → ℂ) {δ γ : GL (Fin 2) ℝ}
    (hδdet : 0 < (δ : Matrix (Fin 2) (Fin 2) ℝ).det) (hδ : f ∣[k] δ = f) {z : ℂ}
    (hγ : f ∣[k] γ = z • f) (i j : ℤ) :
    f ∣[k] (δ ^ i * γ * δ ^ j) = z • f := by
  have hσ : UpperHalfPlane.σ (δ ^ j) = ContinuousAlgEquiv.refl ℝ ℂ := by
    refine σ_eq_refl_of_det_pos ?_
    rw [← Matrix.GeneralLinearGroup.val_det_apply] at hδdet ⊢
    simpa using zpow_pos hδdet j
  rw [SlashAction.slash_mul, SlashAction.slash_mul,
    slash_zpow_eq_self_of_slash_eq k f hδ i, hγ, _root_.ModularForm.smul_slash, hσ,
    ContinuousAlgEquiv.refl_apply, slash_zpow_eq_self_of_slash_eq k f hδ j]

/-- `CuspForm.mcast` does not change the pointwise values of a cusp form: the `CuspForm`
analogue of Mathlib's `ModularForm.mcast_apply`, which Mathlib does not yet provide. -/
lemma _root_.CuspForm.mcast_apply {a b : ℤ} {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : a = b)
    (f : CuspForm Γ a) (hΓ : Γ' = Γ := by rfl) (z : ℍ) : CuspForm.mcast h f hΓ z = f z := (rfl)

namespace SlashAction

/-- Slashing by a fixed element of a group is injective. -/
theorem slash_injective {β G A : Type*} [Group G] [AddMonoid A] [SlashAction β G A]
    (k : β) (g : G) : Function.Injective fun a : A ↦ a ∣[k] g := by
  intro a b h
  simpa [← SlashAction.slash_mul] using congrArg (· ∣[k] g⁻¹) h

/-- **Slashing a `H₁`-invariant element depends only on the right coset.** If `H₁ x = H₁ y`
then `f ∣[k] x = f ∣[k] y`, because `y = (y x⁻¹) x` with `y x⁻¹ ∈ H₁` and the slash by that
factor is trivial on `f`.

It is used in `HeckeSlash/Independence.lean` to show that Hecke slash sums do not depend on the
choice of right-coset representatives. -/
lemma slash_eq_of_rightCoset_eq {β H A : Type*} [Group H] [AddMonoid A] [SlashAction β H A]
    {H₁ : Subgroup H} (k : β) {f : A} (hf : ∀ γ ∈ H₁, f ∣[k] γ = f) {x y : H}
    (h : MulOpposite.op x • (H₁ : Set H) = MulOpposite.op y • (H₁ : Set H)) :
    f ∣[k] x = f ∣[k] y := by
  have hγ : y * x⁻¹ ∈ H₁ := (rightCoset_eq_iff H₁).mp h
  calc f ∣[k] x = (f ∣[k] (y * x⁻¹)) ∣[k] x := by rw [hf _ hγ]
    _ = f ∣[k] (y * x⁻¹ * x) := (SlashAction.slash_mul k (y * x⁻¹) x f).symm
    _ = f ∣[k] y := by rw [inv_mul_cancel_right]

/-- A function has finitely many translates under a slash action exactly when it is invariant under
a subgroup of finite index. -/
theorem finite_range_slash_iff {β H A : Type*} [Group H] [AddMonoid A] [SlashAction β H A]
    {k : β} {f : A} : (Set.range fun γ : H ↦ f ∣[k] γ).Finite ↔
      ∃ H₁ : Subgroup H, H₁.FiniteIndex ∧ ∀ γ ∈ H₁, f ∣[k] γ = f := by
  -- the translates are the orbit of `f` under the left action `γ • f = f ∣[k] γ⁻¹`
  let _ : SMul H A := ⟨fun γ g ↦ g ∣[k] γ⁻¹⟩
  -- this is the definition of the scalar multiplication just introduced
  have hsmul (γ : H) (g : A) : γ • g = g ∣[k] γ⁻¹ := rfl
  let _ : MulAction H A :=
    { one_smul := fun g ↦ by rw [hsmul, inv_one, SlashAction.slash_one]
      mul_smul := fun a b g ↦ by
        rw [hsmul, hsmul, hsmul, _root_.mul_inv_rev, SlashAction.slash_mul] }
  have horbit : MulAction.orbit H f = Set.range fun γ : H ↦ f ∣[k] γ := by
    ext g
    simp only [MulAction.mem_orbit_iff, hsmul, Set.mem_range]
    exact (inv_surjective.exists (p := fun γ : H ↦ f ∣[k] γ = g)).symm
  rw [← horbit, MulAction.finite_orbit_iff_finiteIndex_stabilizer]
  refine ⟨fun h ↦ ⟨_, h, fun γ hγ ↦ ?_⟩, fun ⟨H₁, _, hf⟩ ↦
    Subgroup.finiteIndex_of_le (H := H₁) fun γ hγ ↦ ?_⟩
  · simpa [hsmul] using MulAction.mem_stabilizer_iff.mp (inv_mem hγ)
  · rw [MulAction.mem_stabilizer_iff, hsmul]
    exact hf _ (inv_mem hγ)

end SlashAction

namespace TauCeti

/-- The weight-`k` slash of a constant linear combination. -/
theorem sum_smul_slash {ι α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ]
    (s : Finset ι) (c : ι → α) (f : ι → ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    (∑ j ∈ s, c j • f j) ∣[k] γ = ∑ j ∈ s, c j • f j ∣[k] γ := by
  rw [SlashAction.sum_slash]
  exact Finset.sum_congr rfl fun j _ ↦ ModularForm.SL_smul_slash _ _ _ _

end TauCeti

namespace TauCeti.ModularForm

variable {k : ℤ} {f : ℍ → ℂ}

/-- Negating a matrix of `SL(2, ℤ)` multiplies its weight-`k` slash action by `(-1)^k`, the
scalar by which the central element `-I` acts. -/
@[simp]
theorem SL_slash_neg (k : ℤ) (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    f ∣[k] (-A) = (-1 : ℂ) ^ k • f ∣[k] A := by
  -- `ModularForm.SL_slash` exposes the image of `-I` in `GL (Fin 2) ℝ` through `toGL ∘ map`,
  -- which is `mapGL` unfolded.
  have hGL : toGL (map (Int.castRingHom ℝ) (-1 : SL(2, ℤ))) = -1 := mapGL_neg_one
  rw [← neg_one_mul, SlashAction.slash_mul, ModularForm.SL_slash f (-1), hGL,
    _root_.ModularForm.slash_neg_one]
  -- Mathlib states the `-I` law with the constant function `(-1) ^ k`; as a scalar it is `•`.
  exact ModularForm.SL_smul_slash k A f ((-1 : ℂ) ^ k)

/-- **The central character on `±Γ`.** If `f` is invariant under the weight-`k` slash action of
`Γ`, then every `γ ∈ ±Γ` acts on `f` by `ε(γ) ^ k`, where `ε = Subgroup.signIndicator Γ` is `1` on
`Γ` and `-1` off it: `γ ∈ Γ` acts trivially and `γ ∈ -Γ ∖ Γ` acts by `(-1) ^ k`. On `±Γ` the sign
indicator is a character (`Subgroup.index_subgroupOf_adjoinNegOne_dvd_two`), trivial when
`-1 ∈ Γ` and with value `-1` at `-1` otherwise. So for `-1 ∉ Γ` and odd `k`, a form of weight `k`
on `Γ` transforms under `±Γ` by this character, whose value `(-1) ^ k` at `-1` is the one the
weight forces. For instance, if `-T ∈ Γ` and `k` is odd, `f` is skew-periodic,
`f (τ + 1) = -f τ`, as in Diamond–Shurman, *A First Course in Modular Forms*, §3.2. -/
theorem slash_eq_zpow_signIndicator_smul {Γ : Subgroup SL(2, ℤ)} (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.adjoinNegOne) :
    f ∣[k] γ = ((Γ.signIndicator γ : ℤ) : ℂ) ^ k • f := by
  by_cases h : γ ∈ Γ
  · simp [Γ.signIndicator_of_mem h, hf _ h]
  · have h' : -γ ∈ Γ := (Subgroup.mem_adjoinNegOne_iff.mp hγ).resolve_left h
    rw [Γ.signIndicator_of_notMem h, ← neg_neg γ, SL_slash_neg, hf _ h']
    simp

/-- At weight `0` the slash action of `SL(2, ℤ)` is composition with the Möbius action. -/
theorem SL_slash_zero (f : ℍ → ℂ) (A : SL(2, ℤ)) : f ∣[(0 : ℤ)] A = fun τ ↦ f (A • τ) := by
  funext τ
  rw [_root_.ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]

open Polynomial in
/-- Slashing in weight `0` commutes with evaluating a polynomial in a function. -/
theorem SL_slash_zero_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (f : ℍ → ℂ) (P : R[X]) (A : SL(2, ℤ)) :
    (aeval f P) ∣[(0 : ℤ)] A = aeval (f ∣[(0 : ℤ)] A) P := by
  rw [SL_slash_zero, SL_slash_zero]
  funext τ
  simp only [Polynomial.aeval_pi_apply]

/-- **The eigenvalue of `-1`.** If `-1` acts on a nonzero function `f` in weight `k` by a scalar
`c`, then `c = (-1)^k`: `-1` acts on every function by `(-1)^k`. -/
theorem eq_neg_one_zpow_of_slash_neg_one_eq_smul {c : ℂ} (h : f ∣[k] (-1 : SL(2, ℤ)) = c • f)
    (hf : f ≠ 0) : c = (-1) ^ k := by
  rw [SL_slash_neg k f 1, SlashAction.slash_one] at h
  exact (smul_left_injective ℂ hf h).symm

/-- In odd weight, a function invariant under the weight-`k` slash action of `-1` vanishes,
because `f ∣[k] (-1) = -f`. -/
theorem eq_zero_of_slash_neg_one_eq (h : f ∣[k] (-1 : SL(2, ℤ)) = f) (hk : Odd k) : f = 0 := by
  by_contra hf
  have hc := eq_neg_one_zpow_of_slash_neg_one_eq_smul (c := 1) (by rwa [one_smul]) hf
  rw [hk.neg_one_zpow] at hc
  norm_num at hc

/-- The inversion `S` of `SL(2, ℤ)` acts twice by `S² = -I`, hence on the weight-`k` slash action
by the scalar `(-1)^k`. -/
@[simp]
theorem SL_slash_S_slash_S (k : ℤ) (f : ℍ → ℂ) :
    (f ∣[k] ModularGroup.S) ∣[k] ModularGroup.S = (-1 : ℂ) ^ k • f := by
  rw [← SlashAction.slash_mul, ModularGroup.S_mul_S_eq, SL_slash_neg, SlashAction.slash_one]

/-- Invariance under an element of `SL(2, ℤ)` passes to all its integer powers: the
`SL(2, ℤ)` form of `slash_zpow_eq_self_of_slash_eq`. -/
theorem SL_slash_zpow_eq_self_of_slash_eq {A : SL(2, ℤ)} (hA : f ∣[k] A = f) (j : ℤ) :
    f ∣[k] (A ^ j) = f := by
  have hGL : toGL (map (Int.castRingHom ℝ) (A ^ j)) = toGL (map (Int.castRingHom ℝ) A) ^ j :=
    map_zpow (mapGL ℝ) A j
  rw [ModularForm.SL_slash] at hA ⊢
  rw [hGL]
  exact slash_zpow_eq_self_of_slash_eq k f hA j

/-- **The trace to level one.** If `f` is invariant in weight `k` under a subgroup `Γ` of finite
index in `SL(2, ℤ)`, the sum of the slashes `f ∣[k] q.out⁻¹` over the cosets `q ∈ SL(2, ℤ) ⧸ Γ`
is invariant under `SL(2, ℤ)`. This is Mathlib's `SlashInvariantForm.trace` to level one, with the
cosets indexed in `SL(2, ℤ)` rather than in `GL(2, ℝ)`. -/
theorem sum_slash_out_inv_slash_eq_self {Γ : Subgroup SL(2, ℤ)} [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) (σ : SL(2, ℤ)) :
    (∑ q : SL(2, ℤ) ⧸ Γ, f ∣[k] q.out⁻¹) ∣[k] σ = ∑ q : SL(2, ℤ) ⧸ Γ, f ∣[k] q.out⁻¹ := by
  rw [SlashAction.sum_slash]
  refine Fintype.sum_equiv (MulAction.toPerm σ⁻¹) _ _ fun q ↦ ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ (σ⁻¹ * q.out)
  have hq : σ⁻¹ • q = QuotientGroup.mk (σ⁻¹ * q.out) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  rw [MulAction.toPerm_apply, hq, hγ, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
    SlashAction.slash_mul, hf _ (inv_mem γ.property), SlashAction.slash_mul]

end TauCeti.ModularForm

/-- **The weight-`k` slash formula at a positive-determinant matrix**, free of the `σ` twist:

`f ∣[k] g = fun τ ↦ f (g • τ) * |det g| ^ (k - 1) * denom g τ ^ (-k)`.

Mathlib's `ModularForm.slash_def` carries `σ g` around the value of `f`, which is complex
conjugation on the negative-determinant branch. `ModularForm.SL_slash_def` drops it because
`det = 1`; here positivity alone is what does it. -/
theorem _root_.ModularForm.slash_def_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ) :
    f ∣[k] g = fun τ ↦ f (g • τ) * |(g.det : ℝ)| ^ (k - 1) * denom g τ ^ (-k) := by
  rw [ModularForm.slash_def, σ_eq_refl_of_det_pos hg]
  rfl

/-- The pointwise form of `ModularForm.slash_def_of_det_pos`, matching
`ModularForm.SL_slash_apply`. -/
theorem _root_.ModularForm.slash_apply_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] g) τ = f (g • τ) * |(g.det : ℝ)| ^ (k - 1) * denom g τ ^ (-k) :=
  congrFun (ModularForm.slash_def_of_det_pos k hg f) τ

/-- Slashing by a real upper-triangular matrix with positive diagonal ratio acts by a positive
rescaling followed by a translation, with a constant multiplier. -/
theorem _root_.ModularForm.slash_upperTriangular_eq (k : ℤ) (f : ℍ → ℂ)
    {u : GL (Fin 2) ℝ} (hu : u 1 0 = 0) (hc : 0 < u 0 0 / u 1 1) :
    f ∣[k] u = (((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * ((u 1 1 : ℝ) : ℂ) ^ (-k)) •
      fun τ ↦ f ((u 0 1 / u 1 1 : ℝ) +ᵥ ((⟨u 0 0 / u 1 1, hc⟩ : {x : ℝ // 0 < x}) • τ)) := by
  have hdet := Matrix.GeneralLinearGroup.det_pos_of_apply_one_zero_eq_zero_of_div_pos hu hc
  funext τ
  rw [ModularForm.slash_apply, UpperHalfPlane.σ_eq_refl_of_det_pos hdet,
    UpperHalfPlane.smul_eq_vadd_smul_of_apply_one_zero_eq_zero hu hc, denom, hu]
  simp only [ContinuousAlgEquiv.refl_apply, Complex.ofReal_zero, zero_mul, zero_add,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The slash of `f` by the inverse of `s ∈ SL(2, ℝ)`, read at `s • τ`, is
`denom s τ ^ k * f τ`. -/
theorem _root_.Matrix.SpecialLinearGroup.slash_mapGL_inv_apply_smul (s : SL(2, ℝ)) (k : ℤ)
    (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ s⁻¹) (s • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ s) τ ^ k * f τ := by
  have h1 := Matrix.SpecialLinearGroup.denom_mapGL_mul s⁻¹ s τ
  rw [inv_mul_cancel, map_one, denom_one] at h1
  have h2 : denom (Matrix.SpecialLinearGroup.mapGL ℝ s⁻¹) ((s • τ : ℍ) : ℂ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ s) τ)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos (by simp),
    Matrix.SpecialLinearGroup.mapGL_smul, inv_smul_smul, h2]
  simp [mul_comm]

/-- A function is invariant under the weight-`k` slash action of `h ∈ SL(2, ℝ)` exactly when it
satisfies the weight-`k` transformation law `f (h • τ) = denom h τ ^ k * f τ`. -/
theorem _root_.Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff (h : SL(2, ℝ)) (k : ℤ)
    (f : ℍ → ℂ) :
    f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ h = f ↔
      ∀ τ : ℍ, f (h • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ h) τ ^ k * f τ := by
  have hslash (τ : ℍ) : (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ h) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ h) τ ^ (-k) * f (h • τ) := by
    rw [ModularForm.slash_apply_of_det_pos k (by simp), Matrix.SpecialLinearGroup.mapGL_smul]
    simp [mul_comm]
  have hd (τ : ℍ) := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ h) τ
  refine ⟨fun hf τ ↦ ?_, fun hf ↦ funext fun τ ↦ ?_⟩
  · rw [← congrFun hf τ, hslash, ← mul_assoc, ← zpow_add₀ (hd τ), add_neg_cancel, zpow_zero,
      one_mul]
  · rw [hslash, hf, ← mul_assoc, zpow_neg_mul_zpow_self k (hd τ), one_mul]

/-- The slash of a positive-determinant matrix preserves holomorphy at a point. -/
private theorem mdifferentiableAt_slash_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) {f : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (g • τ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∣[k] g) τ := by
  rw [ModularForm.slash_def_of_det_pos k hg]
  exact ((hf.comp τ (mdifferentiable_smul hg τ)).mul mdifferentiableAt_const).mul
    (mdifferentiable_denom_zpow g _ τ)

/-- The slash of the negative-determinant matrix `J` preserves holomorphy at a point: near `τ` it
is `z ↦ conj (f (-conj z))`. -/
private theorem mdifferentiableAt_slash_J (k : ℤ) {f : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (J • τ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∣[k] J) τ := by
  rw [mdifferentiableAt_iff, coe_J_smul] at hf
  rw [mdifferentiableAt_iff]
  have h := (hf.comp _ differentiable_neg.differentiableAt).star_star
  simp only [starRingEnd_apply, star_star] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with x hx
  simp [ModularForm.slash_def, J_smul, ofComplex_apply_of_im_pos hx]

/-- **The slash preserves holomorphy at a point**: `f ∣[k] g` is holomorphic at `τ` if `f` is
holomorphic at `g • τ`. This is the pointwise form of Mathlib's `MDifferentiable.slash`. -/
theorem _root_.MDifferentiableAt.slash {f : ℍ → ℂ} {g : GL (Fin 2) ℝ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (g • τ)) (k : ℤ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∣[k] g) τ := by
  rcases g.det_ne_zero.lt_or_gt with hg | hg
  · -- Factor through `J` so that the remaining matrix `J * g` has positive determinant.
    have hJg : g = J * (J * g) := by simp [← mul_assoc, ← sq]
    rw [hJg, SlashAction.slash_mul]
    refine mdifferentiableAt_slash_of_det_pos k ?_ (mdifferentiableAt_slash_J k ?_)
    · rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, Units.val_mul, det_J]
      simpa using hg
    · rwa [← mul_smul, ← mul_assoc, ← sq, J_sq, one_mul]
  · exact mdifferentiableAt_slash_of_det_pos k hg hf

/-- Holomorphy of a slash at a point gives holomorphy of the original function at the
transformed point, by applying the inverse slash. -/
theorem TauCeti.mdifferentiableAt_smul_of_slash {k : ℤ} {F : ℍ → ℂ}
    {g : GL (Fin 2) ℝ} {z : ℍ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F ∣[k] g) z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (g • z) := by
  have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((F ∣[k] g) ∣[k] g⁻¹) (g • z) := by
    apply MDifferentiableAt.slash
    simpa only [inv_smul_smul] using hF
  simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using hinv

/-- **The slash read through `ofComplex`**: near each point of `ℍ`, `(f ∣[k] g) ∘ ofComplex` is the
product of the automorphy factor `|det g|^(k - 1) (cw + d)^(-k)` and `f ∘ ofComplex` composed with
the Möbius transformation `w ↦ g • ofComplex w`, for `g` of positive determinant. This is the
germ formula through which regularity of `f ∘ ofComplex` passes to the slash. -/
theorem _root_.ModularForm.slash_comp_ofComplex_eventuallyEq {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] g) ∘ ofComplex =ᶠ[nhds (z : ℂ)] fun w ↦
      ((|g.det.val| : ℝ) : ℂ) ^ (k - 1) * denom g w ^ (-k) *
        ((f ∘ ofComplex) ∘ fun w ↦ ((g • ofComplex w : ℍ) : ℂ)) w := by
  rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards with τ
  simp only [Function.comp_apply, ofComplex_apply, ModularForm.slash_apply,
    σ_eq_refl_of_det_pos hg, ContinuousAlgEquiv.refl_apply]
  ring

/-- **The identity theorem for modular forms.** A modular form whose slash by some `g` vanishes on
a nonempty open subset of the upper half-plane is zero. -/
theorem _root_.ModularFormClass.eq_zero_of_slash_eqOn_zero {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k] (f : F) (g : GL (Fin 2) ℝ)
    {W : Set ℂ} (hWo : IsOpen W) (hWU : W ⊆ {z | 0 < z.im}) (hW : W.Nonempty)
    (h : Set.EqOn ((⇑f ∣[k] g) ∘ ofComplex) 0 W) : ⇑f = 0 := by
  obtain ⟨z₀, hz₀⟩ := hW
  have hd := (UpperHalfPlane.mdifferentiable_iff.mp
    ((ModularFormClass.holo f).slash k g)).analyticOnNhd isOpen_upperHalfPlaneSet
  have hzero := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (hWU hz₀)
    (Filter.eventually_of_mem (hWo.mem_nhds hz₀) h)
  have hslash : ⇑f ∣[k] g = 0 := funext fun τ ↦ by
    simpa [ofComplex_apply] using hzero τ.im_pos
  have := congrArg (· ∣[k] g⁻¹) hslash
  rwa [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, SlashAction.zero_slash]
    at this

/-- **Scalars pass through the slash of a positive-determinant matrix.** Mathlib's
`ModularForm.smul_slash` carries the twist `σ A c`, which is complex conjugation when the
determinant is negative, so scalars do not commute past a general slash. On the positive branch
they do.

This is what makes a Hecke operator `ℂ`-linear: it is a sum of slashes by representatives of
positive determinant. The scalar generality matches `ModularForm.SL_smul_slash`. -/
@[simp]
theorem _root_.ModularForm.smul_slash_of_det_pos {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ]
    (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ)
    (c : α) : (c • f) ∣[k] g = c • f ∣[k] g := by
  ext τ : 1
  simp [ModularForm.slash_apply_of_det_pos k hg, smul_mul_assoc]

/-- A real scalar matrix acts trivially on the upper half-plane, and its weight-`k`
slash is multiplication by the scalar to the power `k - 2`.

The calculation generalizes AINTLIB's `slash_diag_scalar` (Chris Birkbeck, Apache-2.0), in
`LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean` at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`. -/
@[simp]
theorem _root_.ModularForm.slash_scalar (k : ℤ) (u : ℝˣ) (f : ℍ → ℂ) :
    f ∣[k] Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      ((u : ℝ) : ℂ) ^ (k - 2) • f := by
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ℝ) = (u : ℝ) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.det_scalar]
    simp
  have hdetpos : 0 < ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ℝ) := by
    rw [hdet]
    exact (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 u.ne_zero)
  ext z
  rw [ModularForm.slash_apply_of_det_pos k hdetpos, UpperHalfPlane.glScalar_smul,
    UpperHalfPlane.denom_scalar, hdet, abs_of_nonneg (sq_nonneg (u : ℝ))]
  push_cast
  rw [← zpow_natCast (((u : ℝ) : ℂ)) 2, ← _root_.zpow_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zpow_add₀ (by exact_mod_cast u.ne_zero), mul_comm]
  congr 1
  ring_nf

/-- A form invariant under the image in `GL(2, ℝ)` of a subgroup `Γ ≤ SL(2, ℤ)` is fixed by
the weight-`k` slash action of every element of `Γ` — the invariance condition read back at
the `SL₂(ℤ)` level, where congruence subgroups are given. -/
theorem _root_.SlashInvariantFormClass.SL_slash_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    {Γ : Subgroup SL(2, ℤ)} [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k] (f : F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) : ⇑f ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

/-- **The transformation law of a slash-invariant form under a positive-determinant element.**
For `γ ∈ Γ` with `0 < det γ`, `f (γ • τ) = |det γ| ^ (1 - k) * denom γ τ ^ k * f τ`.

Mathlib's `SlashInvariantForm.slash_action_eqn''` is the `det = 1` case, in which the first
factor is `1` and disappears. -/
theorem _root_.SlashInvariantForm.slash_action_eqn_of_det_pos {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [SlashInvariantFormClass F Γ k] (f : F) {γ}
    (hγ : γ ∈ Γ) (hdet : 0 < γ.val.det) (τ : ℍ) :
    f (γ • τ) = ((|(γ.det : ℝ)| : ℝ) : ℂ) ^ (1 - k) * denom γ (τ : ℂ) ^ k * f τ := by
  have hdet_ne : ((|(γ.det : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (abs_pos.mpr (γ.det : ℝˣ).ne_zero).ne'
  have h := congr_fun (SlashInvariantForm.slash_action_eqn f γ hγ) τ
  rw [ModularForm.slash_def, σ_eq_refl_of_det_pos hdet] at h
  simp only [ContinuousAlgEquiv.refl_apply] at h
  -- clear the two inverse factors of the slash action in turn, then read off the exponents
  have hden : denom γ (τ : ℂ) ^ (-k) ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ τ)
  have hpow : ((|(γ.det : ℝ)| : ℝ) : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ hdet_ne
  rw [(eq_mul_inv_iff_mul_eq₀ hpow).mpr ((eq_mul_inv_iff_mul_eq₀ hden).mpr h),
    ← _root_.zpow_neg, ← _root_.zpow_neg, neg_neg, neg_sub]
  ring

/-! ### Translation and slash endomorphisms by positive-determinant matrices -/

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- Translation by `g ∈ GL₂(ℝ)` with `0 < det g` as a linear map on modular forms. -/
noncomputable def translateₗ [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    ModularForm Γ k →ₗ[ℂ] ModularForm (ConjAct.toConjAct g⁻¹ • Γ) k where
  toFun f := translate f g
  map_add' f f' := DFunLike.coe_injective <| by
    simp only [coe_translate, FunLike.coe_add, SlashAction.add_slash]
  map_smul' c f := DFunLike.coe_injective <| by
    simp only [coe_translate, FunLike.coe_smul, RingHom.id_apply,
      ModularForm.smul_slash_of_det_pos k hg]

lemma translateₗ_apply [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (f : ModularForm Γ k) :
    translateₗ g hg f = translate f g := (rfl)

/-- Slashing by a positive-determinant element of the normalizer of `Γ` defines a
`ℂ`-linear endomorphism of `M_k(Γ)`. -/
noncomputable def normalizerSlashₗ [Γ.HasDetOne] {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val)
    (hn : g ∈ Subgroup.normalizer (Γ : Set (GL (Fin 2) ℝ))) :
    Module.End ℂ (ModularForm Γ k) :=
  (restrictₗ k ℂ (Subgroup.conjAct_pointwise_smul_eq_self (inv_mem hn)).ge).comp (translateₗ g hdet)

/-- The normalizer slash endomorphism acts on the underlying function by the weight-`k` slash. -/
@[simp]
theorem coe_normalizerSlashₗ [Γ.HasDetOne] {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val)
    (hn : g ∈ Subgroup.normalizer (Γ : Set (GL (Fin 2) ℝ))) (f : ModularForm Γ k) :
    ⇑(normalizerSlashₗ hdet hn f) = ⇑f ∣[k] g := by
  rw [normalizerSlashₗ, LinearMap.comp_apply, restrictₗ_apply, coe_restrict, translateₗ_apply]
  exact coe_translate f g

end ModularForm

/-! ### Changing the invariance group

Throughout, `Γ' ≤ Γ` are subgroups of `GL(2, ℝ)`.
-/

section ChangeGroup

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

-- The two `ofSlashInvariant` constructions below are deliberately not `@[expose]`, so their
-- characteristic lemmas are written `(rfl)` rather than `rfl`: the parentheses opt out of
-- exporting the definitional equality, which downstream modules do not need and which those
-- lemmas themselves replace.

/-- Two arithmetic subgroups of `GL(2, ℝ)` have the same cusps, namely those of `SL(2, ℤ)`.
This is the standard way to supply the cusp hypothesis of `ModularForm.ofSlashInvariant`. -/
lemma _root_.Subgroup.IsArithmetic.isCusp_of_isCusp [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (c : OnePoint ℝ) (hc : IsCusp c Γ) : IsCusp c Γ' :=
  (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ').mpr
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mp hc)

namespace ModularForm

/-- A modular form for `Γ'` which is slash invariant under a group `Γ` every cusp of which is a
cusp of `Γ'` is a modular form for `Γ`. The hypothesis `hc` on cusps is what makes this
legitimate: without it, enlarging the invariance group can create cusps at which nothing is
known. Two arithmetic groups always satisfy it
(`Subgroup.IsArithmetic.isCusp_of_isCusp`). -/
def ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : ModularForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ModularForm Γ k where
  toFun := f
  slash_action_eq' := hf
  holo' := f.holo'
  bdd_at_cusps' hc' := f.bdd_at_cusps' (hc _ hc')

@[simp]
lemma coe_ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : ModularForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ⇑(ofSlashInvariant hc f hf) = ⇑f := (rfl)

/-- For `Γ' ≤ Γ` with every cusp of `Γ` a cusp of `Γ'`, a modular form for `Γ'` comes from a
modular form for `Γ` exactly when it is `Γ`-slash invariant. -/
lemma mem_range_restrictₗ_iff {R : Type*} [Semiring R] [SMul R ℂ]
    [Module R (ModularForm Γ k)] [Module R (ModularForm Γ' k)]
    [IsSMulApply R (ModularForm Γ k)] [IsSMulApply R (ModularForm Γ' k)] (h : Γ' ≤ Γ)
    (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : ModularForm Γ' k) :
    f ∈ LinearMap.range (restrictₗ k R h) ↔ ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f :=
  ⟨by rintro ⟨g, rfl⟩ γ hγ; exact g.slash_action_eq' γ hγ,
    fun hf ↦ ⟨ofSlashInvariant hc f hf, rfl⟩⟩

variable (Γ) in
/-- Mathlib's trace `ModularForm.trace` from `Γ'` to a group `Γ` in which `Γ'` has finite relative
index, as a `ℂ`-linear map. -/
noncomputable def traceₗ [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ] :
    ModularForm Γ' k →ₗ[ℂ] ModularForm Γ k where
  toFun f := ModularForm.trace Γ f
  map_add' f g := by
    let _ := Fintype.ofFinite (Γ ⧸ Γ'.subgroupOf Γ)
    apply DFunLike.coe_injective
    rw [FunLike.coe_add, coe_trace, coe_trace, coe_trace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on' with
    | H h => rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk,
        SlashInvariantForm.quotientFunc_mk, FunLike.coe_add, SlashAction.add_slash]
  map_smul' c f := by
    let _ := Fintype.ofFinite (Γ ⧸ Γ'.subgroupOf Γ)
    apply DFunLike.coe_injective
    rw [FunLike.coe_smul, coe_trace, coe_trace, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on' with
    | H h =>
      have hdet : 0 < ((h.val⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply,
          Subgroup.HasDetOne.det_eq (inv_mem h.property), Units.val_one]
        exact one_pos
      rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk,
        FunLike.coe_smul, ModularForm.smul_slash_of_det_pos k hdet]

@[simp]
lemma traceₗ_apply [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ] (f : ModularForm Γ' k) :
    traceₗ Γ f = ModularForm.trace Γ f := (rfl)

/-- Tracing the restriction of a form for `Γ` back to `Γ` multiplies it by the relative index.
This is Mathlib's `trace_restrict` for the linear trace. -/
lemma traceₗ_restrict [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ] (h : Γ' ≤ Γ)
    (f : ModularForm Γ k) : traceₗ Γ (restrict h f) = (Γ'.relIndex Γ : ℂ) • f := by
  rw [traceₗ_apply, trace_restrict, Nat.cast_smul_eq_nsmul]

end ModularForm

namespace CuspForm

section restrictₗ

variable (k) (R : Type*) [Semiring R] [SMul R ℂ]
  [Module R (CuspForm Γ k)] [Module R (CuspForm Γ' k)]
  [IsSMulApply R (CuspForm Γ k)] [IsSMulApply R (CuspForm Γ' k)]

/-- Mathlib's restriction `CuspForm.restrict` bundled as a linear map, the cusp-form analogue of
Mathlib's `ModularForm.restrictₗ`. The typeclass assumptions are satisfied for `R = ℝ` and any
levels, or `R = ℂ` if `HasDetOne` is available. -/
def restrictₗ (h : Γ' ≤ Γ) : CuspForm Γ k →ₗ[R] CuspForm Γ' k where
  toFun := restrict h
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; simp

/-- The underlying function of `CuspForm.restrictₗ k R h` is `CuspForm.restrict h`. -/
@[simp]
lemma restrictₗ_apply (h : Γ' ≤ Γ) : ⇑(restrictₗ k R h) = restrict h := (rfl)

lemma restrictₗ_injective (h : Γ' ≤ Γ) : Function.Injective (restrictₗ k R h) :=
  restrict_injective h

end restrictₗ

/-- Translation by a positive-determinant matrix as a complex-linear map on cusp forms. The target
level is written `(toConjAct g)⁻¹ • Γ`, the `simp`-normal form (`ConjAct.toConjAct_inv`) of the
level `toConjAct g⁻¹ • Γ` of Mathlib's `translate`, so that `simp` can evaluate the map with
`coe_translateₗ`. The map transports `translate` to that level with `mcast` along
`ConjAct.toConjAct_inv`. -/
noncomputable def translateₗ [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    CuspForm Γ k →ₗ[ℂ] CuspForm ((ConjAct.toConjAct g)⁻¹ • Γ) k where
  toFun f := mcast rfl (translate f g) (by rw [ConjAct.toConjAct_inv])
  map_add' f f' := by
    ext z
    simp only [mcast_apply, coe_translate, FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
  map_smul' c f := by
    ext z
    simp only [mcast_apply, coe_translate, FunLike.coe_smul, RingHom.id_apply,
      ModularForm.smul_slash_of_det_pos k hg, Pi.smul_apply]

/-- Linear cusp-form translation acts on underlying functions by the weight-`k` slash. -/
@[simp]
theorem coe_translateₗ [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (f : CuspForm Γ k) : ⇑(translateₗ g hg f) = ⇑f ∣[k] g := by
  ext z
  simp only [translateₗ, LinearMap.coe_mk, AddHom.coe_mk, mcast_apply, coe_translate]

/-- Slash by a positive-determinant normalizer as a complex-linear endomorphism of cusp forms. -/
noncomputable def normalizerSlashₗ [Γ.HasDetOne] {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val)
    (hn : g ∈ Subgroup.normalizer (Γ : Set (GL (Fin 2) ℝ))) : Module.End ℂ (CuspForm Γ k) :=
  (restrictₗ k ℂ (by
    rw [← ConjAct.toConjAct_inv]
    exact (Subgroup.conjAct_pointwise_smul_eq_self (inv_mem hn)).ge)).comp (translateₗ g hdet)

/-- The cusp-form normalizer endomorphism acts by the weight-`k` slash on functions. -/
@[simp]
theorem coe_normalizerSlashₗ [Γ.HasDetOne] {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val)
    (hn : g ∈ Subgroup.normalizer (Γ : Set (GL (Fin 2) ℝ))) (f : CuspForm Γ k) :
    ⇑(normalizerSlashₗ hdet hn f) = ⇑f ∣[k] g := by
  rw [normalizerSlashₗ, LinearMap.comp_apply, restrictₗ_apply, coe_restrict, coe_translateₗ]

/-- A cusp form for `Γ'` which is slash invariant under a group `Γ` every cusp of which is a
cusp of `Γ'` is a cusp form for `Γ`; see `ModularForm.ofSlashInvariant` for why the cusp
hypothesis is needed. -/
def ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : CuspForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := hf
  holo' := f.holo'
  zero_at_cusps' hc' := f.zero_at_cusps' (hc _ hc')

@[simp]
lemma coe_ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : CuspForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ⇑(ofSlashInvariant hc f hf) = ⇑f := (rfl)

/-- For `Γ' ≤ Γ` with every cusp of `Γ` a cusp of `Γ'`, a cusp form for `Γ'` comes from a cusp
form for `Γ` exactly when it is `Γ`-slash invariant. -/
lemma mem_range_restrictₗ_iff {R : Type*} [Semiring R] [SMul R ℂ]
    [Module R (CuspForm Γ k)] [Module R (CuspForm Γ' k)]
    [IsSMulApply R (CuspForm Γ k)] [IsSMulApply R (CuspForm Γ' k)] (h : Γ' ≤ Γ)
    (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : CuspForm Γ' k) :
    f ∈ LinearMap.range (restrictₗ k R h) ↔ ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f :=
  ⟨by rintro ⟨g, rfl⟩ γ hγ; exact g.slash_action_eq' γ hγ,
    fun hf ↦ ⟨ofSlashInvariant hc f hf, rfl⟩⟩

end CuspForm

/-! ### Restricting a trace along a factorization -/

section RestrictTrace

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex Γ] [𝒢.IsFiniteRelIndex Γ']

/-- **Restricting a trace along a factorization.** Let `Γ' ≤ Γ` be such that every element of `Γ`
is a product `x * g` with `x ∈ Γ'` and `g ∈ 𝒢`. Then the trace from `𝒢` to `Γ`, restricted to
`Γ'`, is the trace from `𝒢` to `Γ'`.

For congruence subgroups, with `𝒢 = Γ₁(b)`, `Γ = Γ₁(gcd a b)` and `Γ' = Γ₁(a)`
(`CongruenceSubgroup.exists_mul_eq_of_mem_Gamma1_gcd`), it says that the trace from `Γ₁(lcm a b)`
to `Γ₁(a)` of a form of level `Γ₁(b)` is its trace from `Γ₁(b)` to `Γ₁(gcd a b)`, restricted to
`Γ₁(a)`. -/
lemma SlashInvariantForm.restrict_trace (hΓ' : Γ' ≤ Γ)
    (hmul : ∀ h ∈ Γ, ∃ x ∈ Γ', ∃ g ∈ 𝒢, x * g = h) (f : SlashInvariantForm 𝒢 k) :
    restrict hΓ' (SlashInvariantForm.trace Γ f) = SlashInvariantForm.trace Γ' f := by
  let := Fintype.ofFinite (Γ ⧸ 𝒢.subgroupOf Γ)
  let := Fintype.ofFinite (Γ' ⧸ 𝒢.subgroupOf Γ')
  -- the two traces sum over `Γ' ⧸ (𝒢 ⊓ Γ')` and `Γ ⧸ (𝒢 ⊓ Γ)`; the coset map induced by the
  -- inclusion `Γ' → Γ` is injective, and the factorization hypothesis makes it surjective
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE 𝒢 hΓ'
  have he : Function.Bijective e :=
    ⟨e.injective, Subgroup.quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul 𝒢 hΓ' hmul⟩
  ext τ
  rw [coe_restrict, coe_trace, coe_trace, Finset.sum_apply, Finset.sum_apply]
  refine (Fintype.sum_bijective e he _ _ fun q ↦ ?_).symm
  induction q using QuotientGroup.induction_on with
  | H x => simp [e, Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, quotientFunc_mk]

/-- **Restricting a trace along a factorization**, for modular forms: see
`SlashInvariantForm.restrict_trace`. -/
lemma ModularForm.restrict_trace (hΓ' : Γ' ≤ Γ)
    (hmul : ∀ h ∈ Γ, ∃ x ∈ Γ', ∃ g ∈ 𝒢, x * g = h) (f : ModularForm 𝒢 k) :
    restrict hΓ' (ModularForm.trace Γ f) = ModularForm.trace Γ' f :=
  ModularForm.ext fun τ ↦ congrFun (congrArg DFunLike.coe
    (SlashInvariantForm.restrict_trace hΓ' hmul f.toSlashInvariantForm)) τ

/-- **Restricting a trace along a factorization**, for cusp forms: see
`SlashInvariantForm.restrict_trace`. -/
lemma CuspForm.restrict_trace (hΓ' : Γ' ≤ Γ)
    (hmul : ∀ h ∈ Γ, ∃ x ∈ Γ', ∃ g ∈ 𝒢, x * g = h) (f : CuspForm 𝒢 k) :
    restrict hΓ' (CuspForm.trace Γ f) = CuspForm.trace Γ' f :=
  CuspForm.ext fun τ ↦ congrFun (congrArg DFunLike.coe
    (SlashInvariantForm.restrict_trace hΓ' hmul f.toSlashInvariantForm)) τ

end RestrictTrace

end ChangeGroup

/-! ### Constant forms at nonzero weight -/

namespace TauCeti.ModularForm

open ModularGroup

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- A constant slash-invariant form of nonzero weight vanishes if its group contains a
determinant-one matrix with nonzero lower-left entry. No holomorphy or cusp condition is needed.

This extends Mathlib's level-one `SlashInvariantForm.wt_eq_zero_of_eq_const`: the nonconstant
automorphy factor, rather than invariance under `S` itself, excludes a nonzero constant. -/
theorem eq_zero_of_eq_const_of_weight_ne_zero
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ k] {f : F} {c : ℂ}
    (hf : ⇑f = Function.const ℍ c)
    (hk : k ≠ 0) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ) (hdet : γ.det = 1)
    (hc : γ 1 0 ≠ 0) : c = 0 := by
  by_contra hc0
  let z : ℍ := ⟨Complex.I * (2 / |γ 1 0| : ℝ), by
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    positivity⟩
  have hdetpos : 0 < γ.val.det := by
    simp [← GeneralLinearGroup.val_det_apply, hdet]
  have h := SlashInvariantForm.slash_action_eqn_of_det_pos f hγ hdetpos z
  simp only [hdet, Units.val_one, abs_one, Complex.ofReal_one, _root_.one_zpow, one_mul] at h
  rw [hf, Function.const_apply, Function.const_apply] at h
  have hd : denom γ z ^ k = 1 := mul_right_cancel₀ hc0 (by simpa using h.symm)
  have hnorm : ‖denom γ z‖ = 1 := by
    apply (zpow_left_inj₀ (norm_nonneg _) zero_le_one hk).mp
    simpa only [norm_zpow, norm_one, _root_.one_zpow] using congrArg norm hd
  have him : |(denom γ z).im| = 2 := by
    simp [denom, z, Complex.mul_im, abs_mul, abs_div, abs_abs]
    field_simp
  have hle := Complex.abs_im_le_norm (denom γ z)
  rw [him, hnorm] at hle
  norm_num at hle

/-- A group with finite-index intersection with the modular group contains a matrix in that
intersection with nonzero lower-left entry. -/
theorem exists_mem_lowerLeft_ne_zero [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ] :
    ∃ γ ∈ Γ ⊓ 𝒮ℒ, γ 1 0 ≠ 0 := by
  let u : SL(2, ℤ) := S * T * S⁻¹
  have hu : mapGL ℝ u ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨u, rfl⟩
  obtain ⟨n, hn, _, hmem⟩ := Γ.exists_pow_mem_of_relIndex_ne_zero Γ.relIndex_ne_zero hu
  refine ⟨mapGL ℝ u ^ n, hmem, ?_⟩
  have hp : u ^ n = S * T ^ n * S⁻¹ := by simp [u, conj_pow]
  have he : (u ^ n : SL(2, ℤ)) 1 0 = -(n : ℤ) := by
    rw [hp, ← zpow_natCast]
    simp only [coe_mul, ModularGroup.S_inv, coe_neg, coe_S, coe_T_zpow]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← map_pow, mapGL_coe_matrix, map_apply_coe]
  simp only [Matrix.map_apply, he]
  simp [algebraMap_int_eq, hn.ne']

/-- A slash-invariant form of nonzero weight whose group has finite-index intersection with the
modular group cannot be a nonzero constant. -/
theorem eq_zero_of_eq_const [Subgroup.IsFiniteRelIndex Γ 𝒮ℒ]
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ k] {f : F} {c : ℂ}
    (hf : ⇑f = Function.const ℍ c) (hk : k ≠ 0) : c = 0 := by
  obtain ⟨γ, hγ, hc⟩ := exists_mem_lowerLeft_ne_zero (Γ := Γ)
  exact eq_zero_of_eq_const_of_weight_ne_zero hf hk hγ.1
    (Subgroup.HasDetOne.det_eq hγ.2) hc

end TauCeti.ModularForm

namespace TauCeti.ModularForm

/-- Pointwise sums preserve local scalar covariance of a common weight. -/
theorem add_slash_eqOn_of_slash_eqOn {u : ℤ} {F G : ℍ → ℂ} {g : GL (Fin 2) ℝ}
    {U : Set ℍ} (hF : Set.EqOn (F ∣[u] g) F U)
    (hG : Set.EqOn (G ∣[u] g) G U) :
    Set.EqOn ((F + G) ∣[u] g) (F + G) U := by
  intro z hz
  rw [SlashAction.add_slash]
  simp only [Pi.add_apply]
  rw [hF hz, hG hz]

end TauCeti.ModularForm
