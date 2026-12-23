/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.RepresentationTheory.Coinduced.DeltaForm

/-!
# Algebraic modular forms supported on one class

Let `V` be a hermitian space with an adelic frame, `ρ` a representation of `G_∞(s)` on `W`, `K` an
open subgroup of `G_f` and `χ` a character of `K` with open kernel. Then every coinduced function
of level `(K, χ)` is smooth, so the forms of level `(K, χ)` are the whole `χ`-weight space
(`TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_eq_weightSpace`). In particular the
delta form `Representation.coindDeltaFormₗ` at a point `x` of `G_f` is a form of level `(K, χ)`
supported on the class of `x`: the **class form** `v ↦ δ_x(v)`
(`TauCeti.FramedHermitianSpace.levelDeltaForm`), with value
`δ_x(v)(y) = ∑ χ(x⁻¹ γ y) • ρ(γ_∞)⁻¹ v` over the rational points `γ` with `x⁻¹ γ_f y ∈ K`.

For a pairing `P` on `W` invariant under `ρ`, characters `χ'`, `χ` with `σ(χ'(k)) χ(k) = 1`
and a point `x` whose stabiliser `Γ_{V,f} ∩ x K x⁻¹` is finite, the class form is the reproducing
kernel of evaluation at `x`: the class sum, weighted by the inverse orders of the stabilisers, of
`P(δ_x(v), f)`, for the class form of level `(K, χ')`, is `P(v, f(x))` for every form `f` of level
`(K, χ)` (`TauCeti.FramedHermitianSpace.doubleCosetClassSum_pairing_levelDeltaForm`). For a
unitary `ρ` and a unitary `χ` this is the reproducing property `⟪δ_x(v), f⟫ = ⟪v, f(x)⟫` of Gross's
class-sum inner product (`TauCeti.FramedHermitianSpace.doubleCosetClassSum_inner_levelDeltaForm`).

## Main definitions

* `TauCeti.FramedHermitianSpace.levelDeltaForm`: the class form `v ↦ δ_x(v)`, a linear map from
  `W` to the forms of level `(K, χ)`.

## Main results

* `TauCeti.FramedHermitianSpace.levelDeltaForm_apply_eq_zero_of_mk_ne`: the class form vanishes
  off the class of `x`.
* `TauCeti.FramedHermitianSpace.doubleCosetClassSum_pairing_levelDeltaForm`: the reproducing
  property `P(δ_x(v), f) = P(v, f(x))` for the class sum and an invariant pairing `P`, and
  `TauCeti.FramedHermitianSpace.doubleCosetClassSum_inner_levelDeltaForm`: its case
  `⟪δ_x(v), f⟫ = ⟪v, f(x)⟫`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

Adapted from `New.Rows.classForm` and `New.Rows.inner_classForm` in
`src/New/OneLift/TestedForms.lean` and from `New.deltaForm`
in `src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
Apache 2.0, descending from grh-lean, Copyright 2026 Anthropic, PBC). There the class form is
stated for the forms of a descent pair; here it is stated for any open level and character with
open kernel on any framed hermitian space.
-/

public section

open Matrix NumberField Representation
open scoped InnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

section Level

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W) {χ : K →* A}

/-- **The class form** at a point `x` of `G_f`, for an open level `K` and a character `χ` with
open kernel: the linear map `v ↦ δ_x(v)` from `W` to the forms of level `(K, χ)`, where
`δ_x(v)(y) = ∑ χ(x⁻¹ γ y) • ρ(γ_∞)⁻¹ v` over the rational points `γ` with `x⁻¹ γ_f y ∈ K`. -/
noncomputable def levelDeltaForm (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hχ : IsOpen (χ.ker : Set K)) (x : finiteAdelicUnitaryGroup E ι) :
    W →ₗ[A] V.algebraicModularFormsOfLevel ρ K χ :=
  (LinearEquiv.ofEq _ _ (V.algebraicModularFormsOfLevel_eq_weightSpace ρ hK hχ).symm).toLinearMap ∘ₗ
    coindDeltaFormₗ (V.coefficientRep ρ) χ V.finiteRationalEmbedding_injective x

/-- The function underlying the class form is the delta form `Representation.coindDeltaForm`. -/
@[simp]
theorem levelDeltaForm_apply_val_val (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hχ : IsOpen (χ.ker : Set K)) (x : finiteAdelicUnitaryGroup E ι) (v : W) :
    (V.levelDeltaForm ρ hK hχ x v).val.val =
      coindDeltaForm (V.coefficientRep ρ) V.finiteRationalEmbedding χ x v := by
  simp only [levelDeltaForm, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, coindDeltaFormₗ_apply_val_val]

/-- The class form at `x` vanishes off the class `Γ_{V,f} x K` of `x`. -/
theorem levelDeltaForm_apply_eq_zero_of_mk_ne
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) (hχ : IsOpen (χ.ker : Set K))
    {x y : finiteAdelicUnitaryGroup E ι} (v : W)
    (hy : DoubleCoset.mk V.finiteRationalPoints K y ≠ DoubleCoset.mk V.finiteRationalPoints K x) :
    (V.levelDeltaForm ρ hK hχ x v).val.val y = 0 := by
  rw [finiteRationalPoints_def] at hy
  rw [levelDeltaForm_apply_val_val]
  exact coindDeltaForm_eq_zero_of_mk_ne _ χ V.finiteRationalEmbedding_injective v hy

end Level

section Pairing

variable {A W M' : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommGroup M']
  [Module A M'] [Module ℚ M'] {ρ : Representation A (infiniteAdelicUnitaryGroup E s) W}
  {χ χ' : K →* A}

/-- **The reproducing property of the class form, for a pairing.** Let `K` be an open level, `χ`
and `χ'` characters of `K` with `σ(χ'(k)) χ(k) = 1`, the kernel of `χ'` open, `P` a
`σ`-sesquilinear pairing on `W` invariant under `ρ`, and `x` a point whose stabiliser
`Γ_{V,f} ∩ x K x⁻¹` is finite. Then the class sum, weighted by the inverse orders of the
stabilisers, of `P(δ_x(v), f)`, for the class form `δ_x(v)` of level `(K, χ')`, is `P(v, f(x))`
for every form `f` of level `(K, χ)`. -/
theorem doubleCosetClassSum_pairing_levelDeltaForm {σ : A →+* A} (P : W →ₛₗ[σ] W →ₗ[A] M')
    (hP : ∀ g (v w : W), P (ρ g v) (ρ g w) = P v w)
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) (hχ' : IsOpen (χ'.ker : Set K))
    (hχ₁ : ∀ k, σ (χ' k) * χ k = 1) (x : finiteAdelicUnitaryGroup E ι)
    [hx : Finite (mackeySubgroup x K V.finiteRationalPoints)] (v : W)
    (f : V.algebraicModularFormsOfLevel ρ K χ) :
    doubleCosetClassSum V.finiteRationalPoints K
        (fun g ↦ P ((V.levelDeltaForm ρ hK hχ' x v).val.val g) (f.val.val g)) =
      P v (f.val.val x) := by
  rw [finiteRationalPoints_def] at hx ⊢
  simp only [levelDeltaForm_apply_val_val]
  exact doubleCosetClassSum_pairing_coindDeltaForm V.finiteRationalEmbedding_injective P
    (fun γ a b ↦ by simp only [coefficientRep_apply, hP]) hχ₁ x v
    ⟨f.val, mem_weightSpace_coind_comp_subtype_iff.2
      ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 f.property).2⟩

end Pairing

section Inner

variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E s) W} {χ : K →* 𝕜}

/-- **The reproducing property of the class form.** For a unitary representation `ρ`, an open
level `K` with a unitary character `χ` of open kernel, and a point `x` whose stabiliser
`Γ_{V,f} ∩ x K x⁻¹` is finite, the class sum, weighted by the inverse orders of the stabilisers,
of `⟪δ_x(v), f⟫` is `⟪v, f(x)⟫` for every form `f` of level `(K, χ)`. -/
theorem doubleCosetClassSum_inner_levelDeltaForm (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜))
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) (hχ : IsOpen (χ.ker : Set K))
    (hχ₁ : ∀ k, ‖χ k‖ = 1) (x : finiteAdelicUnitaryGroup E ι)
    [Finite (mackeySubgroup x K V.finiteRationalPoints)] (v : W)
    (f : V.algebraicModularFormsOfLevel ρ K χ) :
    doubleCosetClassSum V.finiteRationalPoints K
        (fun g ↦ ⟪(V.levelDeltaForm ρ hK hχ x v).val.val g, f.val.val g⟫_𝕜) =
      ⟪v, f.val.val x⟫_𝕜 :=
  V.doubleCosetClassSum_pairing_levelDeltaForm (innerₛₗ 𝕜) hρ.apply hK hχ
    (fun k ↦ by simpa only [hχ₁, RCLike.ofReal_one, one_pow] using RCLike.conj_mul (χ k)) x v f

end Inner

end TauCeti.FramedHermitianSpace
