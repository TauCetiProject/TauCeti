/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation

/-!
# The Fricke slash operator on modular and cusp forms

The Fricke matrix `W = !![0, -1; N, 0]` of `TauCeti/NumberTheory/ModularForms/Fricke/Matrix.lean`
normalizes `Γ₁(N)`, by `frickeConjSL_mem_Gamma1` of
`TauCeti/NumberTheory/ModularForms/Fricke/Conjugation.lean`. Read in `GL (Fin 2) ℝ` that is the
subgroup identity `Gamma1_map_inv_conjAct_frickeGL_eq`, and this file packages `f ↦ f ∣[k] W` as
a `ℂ`-linear endomorphism `frickeOperator` of `M_k(Γ₁(N))` and `frickeOperatorCusp` of
`S_k(Γ₁(N))`.

## What this operator is, and what it is not

`frickeOperator` is the **raw slash by `W`**: it carries no normalizing scalar, and it is
therefore **not an involution**. With mathlib's weight-`k` slash and `W² = (-N) • 1`
(`frickeGL_sq`) it squares to multiplication by the scalar `N ^ (2 * (k - 1)) * (-N) ^ (-k)`,
that is `(-1) ^ k * N ^ (k - 2)`. That scalar is `frickeScalar N k` and the identity is
`frickeGL_sq_slash`, both in `TauCeti/NumberTheory/ModularForms/Fricke/Involution.lean`; they are
not restated here.

The **normalized** Fricke operator is `𝒲_N = (√N) ^ (2 - k) • (· ∣[k] W)`, which brings that
scalar down to `(-1) ^ k` and so is an involution in even weight — the weights the sign theory
lives in. Statements about signs, eigenvalues and functional equations are about `𝒲_N`, not about
the map defined here. The name `frickeOperator` is AINTLIB's own name for the un-normalized map
that this file ports; a consumer wanting `𝒲_N` must supply the normalization.

## Construction

Both operators are mathlib's `ModularForm.translate`/`CuspForm.translate` — which slash by an
arbitrary `g : GL (Fin 2) ℝ` and carry holomorphy and the cusp conditions with them — transported
back to level `Γ₁(N)` along `Gamma1_map_inv_conjAct_frickeGL_eq` with `mcast`. This is the
construction `diamondOpAux` of `TauCeti/NumberTheory/ModularForms/DiamondOperators.lean` already
uses for conjugation by `Γ₀(N)`. Nothing about the cusps is proved here.

## `ℂ`-linearity

Scalars commute past a slash only on the positive-determinant branch — mathlib's
`ModularForm.smul_slash` otherwise carries the twist `σ A c`, which is complex conjugation.
`det W = N > 0`, so `ModularForm.smul_slash_of_det_pos` of
`TauCeti/NumberTheory/ModularForms/Basic.lean` applies and gives `map_smul'` for both operators.

## The diamond shift

`W` conjugates a representative `σ ∈ Γ₀(N)` of `d : (ZMod N)ˣ` into `frickeConjGamma0 σ`, whose
diamond label is `d⁻¹` (`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`). So `W` does not commute
with the diamond operators; it shifts them, `W ∘ ⟨d⟩ = ⟨d⁻¹⟩ ∘ W`. Read on a nebentypus space
this says `W` carries `M_k(Γ₁(N), χ)` into `M_k(Γ₁(N), χ⁻¹)`, which is what the character-space
transport of the later Fricke rungs is built from.

## Main definitions

* `TauCeti.frickeOperator`: the un-normalized Fricke slash operator on `M_k(Γ₁(N))`.
* `TauCeti.frickeOperatorCusp`: the un-normalized Fricke slash operator on `S_k(Γ₁(N))`.

## Main results

* `TauCeti.Gamma1_map_inv_conjAct_frickeGL_eq`: `W` normalizes the image of `Γ₁(N)` in
  `GL (Fin 2) ℝ`. This is the group-level content of the construction, and what the later rungs
  (the character-space transport, the `W_Q` family) consume.
* `TauCeti.coe_frickeOperator`, `TauCeti.coe_frickeOperatorCusp`: on underlying functions both
  operators are `⇑f ∣[k] W`.
* `TauCeti.frickeOperator_coe_cuspForm`: the two operators agree under the coercion
  `S_k(Γ₁(N)) → M_k(Γ₁(N))`.
* `TauCeti.frickeOperator_diamondOp`, `TauCeti.frickeOperatorCusp_diamondOpCusp`: the
  **diamond shift** `W ∘ ⟨d⟩ = ⟨d⁻¹⟩ ∘ W`, on modular and on cusp forms.
* `TauCeti.frickeGL_smul_eq_S_smul`: on `ℍ`, `W` acts as `τ ↦ -1 / (N τ)`, the inversion `S`
  after the dilation by `N`.
* `TauCeti.frickeGL_smul_frickeGL_smul`: on `ℍ`, `W` acts as an involution, as `W²` is scalar.
* `TauCeti.coe_frickeGL_smul`: the action of `W` on `ℍ` in coordinates, `τ ↦ -1 / (N τ)`.
* `TauCeti.frickeGL_smul_smul`: on `ℍ`, `W` carries the action of `σ ∈ Γ₀(N)` to that of
  `W σ W⁻¹`.
* `TauCeti.frickeGL_one`, `TauCeti.frickeOperator_one_apply`: at level one `W₁` is the inversion
  `S`, so the Fricke operator of level one fixes every form.

## Provenance

Ported from the AINTLIB `LeanModularForms` project
([`LeanModularForms/HeckeRIngs/GL2/Fricke.lean`](https://github.com/CBirkbeck/AINTLIB),
commit `340875adfb2`, Apache-2.0, Chris Birkbeck).

AINTLIB slashes by `(frickeGL N : GL (Fin 2) ℚ)` and lets the coercion to `GL (Fin 2) ℝ` do the
work, so its `frickeSlash_invariant` consumes the hand-transported identity
`glMap_frickeGL_mul_mapGL`; here `W` is read over `ℝ` directly, as an instance of the
field-parameterized `frickeGL_mul_mapGL`, so no transport lemma appears. For the same reason
AINTLIB's `frickeGL_det_pos` is `val_det_frickeGL_pos` read at `ℝ`.

Neither the slash-invariance nor the cusp conditions are ported. AINTLIB builds both operators
field by field, deriving invariance from its own `frickeSlash_invariant` and rebuilding the image
cusp by hand out of `isCusp_SL2Z_iff` before descending along the finite index of `Γ₁(N)` in
`SL₂(ℤ)`. Here the normalizer identity `Gamma1_map_inv_conjAct_frickeGL_eq` reduces both
operators to `translate`, which mathlib proves for an arbitrary real matrix, so neither argument
is needed.

AINTLIB proves `ℂ`-linearity with its own `smul_slash_pos_det`; the corresponding TauCeti lemma
`ModularForm.smul_slash_of_det_pos` was already on hand, and is more general (any scalar `α`
acting on `ℂ` by an `IsScalarTower`, rather than `ℂ` itself).

The source states the diamond shift through AINTLIB's `Gamma0MapUnits`, the unit-valued
refinement of mathlib's `CongruenceSubgroup.Gamma0Map`, which TauCeti does not define. It is
ported here over the composite `(Gamma0Map N).toHomUnits` that this repository already uses for
the diamond label — the same substitution by which `Gamma0MapUnits_frickeConjSL` became
`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv` in `Fricke/Conjugation.lean`, and the reason no
`Gamma0MapUnits` definition is needed to state it. AINTLIB evaluates `⟨d⟩` on a representative
through its private `diamondOp_eq_diamondOpAux`; the public `coe_diamondOp` does that here, so
no auxiliary is introduced. The cusp-form twin `frickeOperatorCusp_diamondOpCusp` and the
action lemmas `frickeGL_smul_eq_S_smul`, `coe_frickeGL_smul` and `frickeGL_smul_smul` have no
counterpart in the source.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §5.
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The Fricke matrix acts on `ℍ` as `τ ↦ -1 / (N τ)`**: the inversion `S` after the dilation
`τ ↦ N τ` by the positive real `N`. -/
public theorem frickeGL_smul_eq_S_smul (τ : ℍ) :
    frickeGL ℝ N • τ =
      ModularGroup.S • ((⟨N, Nat.cast_pos.mpr (NeZero.pos N)⟩ : {r : ℝ // 0 < r}) • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos val_det_frickeGL_pos, modular_S_smul]
  simp [num, denom, coe_pos_real_smul, inv_neg, neg_div]

/-- **The Fricke matrix acts on `ℍ` as an involution**: `W² = (-N) • 1` is scalar
(`frickeGL_sq`), and scalar matrices act trivially. Unlike the slash by `W`, which squares to the
nonzero scalar `frickeScalar N k`, the Möbius action of `W` squares to the identity. -/
@[simp]
public theorem frickeGL_smul_frickeGL_smul (τ : ℍ) : frickeGL ℝ N • frickeGL ℝ N • τ = τ := by
  rw [← mul_smul, ← sq, frickeGL_sq, glScalar_smul]

/-- **The Fricke involution of `ℍ` in coordinates**: the Fricke matrix `!![0, -1; N, 0]` acts as
`τ ↦ -1 / (N τ)`. -/
public theorem coe_frickeGL_smul (τ : ℍ) : ((frickeGL ℝ N • τ : ℍ) : ℂ) = -1 / (N * τ) := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom, coe_frickeGL]

/-- The Fricke matrix carries the action of `σ ∈ Γ₀(N)` on `ℍ` to that of `W σ W⁻¹`. -/
public theorem frickeGL_smul_smul (σ : Gamma0 N) (τ : ℍ) :
    frickeGL ℝ N • ((σ : SL(2, ℤ)) • τ) = frickeConjSL σ • frickeGL ℝ N • τ := by
  rw [ModularGroup.sl_moeb, ModularGroup.sl_moeb, smul_smul, smul_smul]
  exact congrArg (· • τ) (frickeGL_mul_mapGL ℝ σ)

/-- **`W` normalizes `Γ₁(N)` in `GL (Fin 2) ℝ`**: conjugating the image of `Γ₁(N)` by the Fricke
matrix returns that same subgroup. This is `frickeConjSL_mem_Gamma1` — that `W σ W⁻¹` stays in
`Γ₁(N)` — turned into a statement about the subgroup itself, which is the form the operators
below and the later Fricke rungs consume.

Both inclusions come from the normalization identities of `Fricke/Conjugation.lean`:
`frickeGL_mul_mapGL` moves `W` rightwards past `σ` and gives `⊇`, and `mapGL_mul_frickeGL`
moves it leftwards and gives `⊆`. The shape matches `Gamma1_map_inv_conjAct_eq`, the same
statement for conjugation by `Γ₀(N)`. -/
public theorem Gamma1_map_inv_conjAct_frickeGL_eq :
    ConjAct.toConjAct (frickeGL ℝ N)⁻¹ • (Gamma1 N).map (mapGL ℝ) = (Gamma1 N).map (mapGL ℝ) := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, hτy⟩
    refine ⟨frickeConjSL ⟨τ, Gamma1_le_Gamma0 N hτ⟩, frickeConjSL_mem_Gamma1 τ hτ, ?_⟩
    have h : mapGL ℝ τ * frickeGL ℝ N
        = frickeGL ℝ N * mapGL ℝ (frickeConjSL ⟨τ, Gamma1_le_Gamma0 N hτ⟩) :=
      mapGL_mul_frickeGL ℝ ⟨τ, Gamma1_le_Gamma0 N hτ⟩
    rw [hτy] at h
    refine (mul_left_cancel (a := frickeGL ℝ N) ?_).symm
    rw [← h]
    group
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨frickeConjSL ⟨σ, Gamma1_le_Gamma0 N hσ⟩, frickeConjSL_mem_Gamma1 σ hσ, ?_⟩
    have h : frickeGL ℝ N * mapGL ℝ σ
        = mapGL ℝ (frickeConjSL ⟨σ, Gamma1_le_Gamma0 N hσ⟩) * frickeGL ℝ N :=
      frickeGL_mul_mapGL ℝ ⟨σ, Gamma1_le_Gamma0 N hσ⟩
    rw [h]
    group

/-- **The Fricke slash operator** on `M_k(Γ₁(N))`: `f ↦ f ∣[k] W` for `W = !![0, -1; N, 0]`,
as a `ℂ`-linear endomorphism.

This is mathlib's `ModularForm.translate` by `W`, whose level `W⁻¹ Γ₁(N) W` is `Γ₁(N)` again by
`Gamma1_map_inv_conjAct_frickeGL_eq`; `mcast` transports it back. It carries **no** normalizing
scalar and is not an involution — see the module docstring. -/
public noncomputable def frickeOperator (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    ModularForm.mcast rfl (ModularForm.translate f (frickeGL ℝ N))
      Gamma1_map_inv_conjAct_frickeGL_eq.symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (frickeGL ℝ N) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun (ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos ⇑f c) z

/-- On underlying functions the Fricke slash operator is `⇑f ∣[k] W`. -/
@[simp]
public theorem coe_frickeOperator (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(frickeOperator (N := N) k f) : ℍ → ℂ) = ⇑f ∣[k] frickeGL ℝ N := (rfl)

/-- **The Fricke slash operator on cusp forms** `S_k(Γ₁(N))`: the cusp-form counterpart of
`frickeOperator`, built the same way from `CuspForm.translate`, so vanishing at the cusps comes
from mathlib exactly as boundedness does. -/
public noncomputable def frickeOperatorCusp (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    CuspForm.mcast rfl (CuspForm.translate f (frickeGL ℝ N))
      Gamma1_map_inv_conjAct_frickeGL_eq.symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (frickeGL ℝ N) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun (ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos ⇑f c) z

/-- On underlying functions the Fricke slash operator on cusp forms is `⇑f ∣[k] W`. -/
@[simp]
public theorem coe_frickeOperatorCusp (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(frickeOperatorCusp (N := N) k f) : ℍ → ℂ) = ⇑f ∣[k] frickeGL ℝ N := (rfl)

/-- **The two Fricke slash operators agree under the coercion** `S_k(Γ₁(N)) → M_k(Γ₁(N))`:
both slash by `W`, which does not see whether a form vanishes at the cusps. This is the
counterpart of `diamondOp_coe_cuspForm` for the diamond operators. -/
@[simp]
public theorem frickeOperator_coe_cuspForm (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    frickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (frickeOperatorCusp k f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  DFunLike.coe_injective <| by
    rw [coe_frickeOperator, ModularFormClass.coe_modularForm, ModularFormClass.coe_modularForm,
      coe_frickeOperatorCusp]

/-- **The diamond shift** `W ∘ ⟨d⟩ = ⟨d⁻¹⟩ ∘ W` on `M_k(Γ₁(N))`: the Fricke operator does not
commute with the diamond operators, it inverts their label. Read on a nebentypus space this says
`W` carries `M_k(Γ₁(N), χ)` into `M_k(Γ₁(N), χ⁻¹)`. -/
@[simp]
public theorem frickeOperator_diamondOp (k : ℤ) (d : (ZMod N)ˣ) :
    (frickeOperator (N := N) k).comp (diamondOp k d) =
      (diamondOp k d⁻¹).comp (frickeOperator (N := N) k) := by
  -- `W` moves a representative `g` of `d` across it as `frickeConjSL g`
  -- (`mapGL_mul_frickeGL`), and that matrix carries the label `d⁻¹`
  -- (`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`). `coe_diamondOp` evaluates a diamond
  -- operator at any representative with the right label, so both sides become one slash by a
  -- product.
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_frickeOperator,
    coe_diamondOp k d g hg, coe_diamondOp k d⁻¹ (frickeConjGamma0 g) (by simp [hg]),
    coe_frickeOperator, ← SlashAction.slash_mul, ← SlashAction.slash_mul, coe_frickeConjGamma0,
    mapGL_mul_frickeGL]

/-- **The diamond shift on cusp forms**: the `S_k(Γ₁(N))` counterpart of
`frickeOperator_diamondOp`. -/
@[simp]
public theorem frickeOperatorCusp_diamondOpCusp (k : ℤ) (d : (ZMod N)ˣ) :
    (frickeOperatorCusp (N := N) k).comp (diamondOpCusp k d) =
      (diamondOpCusp k d⁻¹).comp (frickeOperatorCusp (N := N) k) := by
  -- Both operators commute with the coercion `S_k(Γ₁(N)) → M_k(Γ₁(N))`, so this is the modular
  -- identity read on the image; no second representative-and-slash argument is needed.
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective (funext fun z ↦ ?_)
  have h := LinearMap.congr_fun (frickeOperator_diamondOp (N := N) k d)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diamondOp_coe_cuspForm,
    frickeOperator_coe_cuspForm, frickeOperator_coe_cuspForm, diamondOp_coe_cuspForm] at h
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun h z

/-- **The Fricke matrix of level one is the inversion `S`**: `!![0, -1; 1, 0]` is the image of
`S ∈ SL(2, ℤ)` in `GL (Fin 2) ℝ`. -/
public theorem frickeGL_one : frickeGL ℝ 1 = mapGL ℝ ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_frickeGL, ModularGroup.S]

/-- **The Fricke operator of level one is the identity**: `W₁ = S` lies in `Γ₁(1) = SL(2, ℤ)`, so
it fixes every level-one form. -/
@[simp]
public theorem frickeOperator_one_apply {k : ℤ} (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator (N := 1) k f = f := by
  have hS : frickeGL ℝ 1 ∈ (Gamma1 1).map (mapGL ℝ) := by
    rw [Gamma1_one_map_eq_SL, frickeGL_one]
    exact ⟨_, rfl⟩
  exact DFunLike.coe_injective <| by
    rw [coe_frickeOperator, SlashInvariantForm.slash_action_eqn f _ hS]

end TauCeti
