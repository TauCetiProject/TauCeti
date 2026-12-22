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
delta form `Representation.coindDeltaForm` at a point `x` of `G_f` is a form of level `(K, χ)`
supported on the class of `x`: the **class form** `v ↦ δ_x(v)`
(`TauCeti.FramedHermitianSpace.levelDeltaForm`), with value
`δ_x(v)(y) = ∑ χ(x⁻¹ γ y) • ρ(γ_∞)⁻¹ v` over the rational points `γ` with `x⁻¹ γ_f y ∈ K`.

For a unitary `ρ` and a unitary `χ`, the class form is the reproducing kernel of evaluation at `x`
for Gross's class-sum inner product: the class sum, weighted by the inverse orders of the
stabilisers, of `⟪δ_x(v), f⟫` is `⟪v, f(x)⟫` for every form `f` of level `(K, χ)`
(`TauCeti.FramedHermitianSpace.doubleCosetClassSum_inner_levelDeltaForm`).

## Main definitions

* `TauCeti.FramedHermitianSpace.levelDeltaForm`: the class form `v ↦ δ_x(v)`, a linear map from
  `W` to the forms of level `(K, χ)`.

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevel_eq_weightSpace`: for an open level
  and a character with open kernel, the forms of the level are the coinduced functions of the
  level.
* `TauCeti.FramedHermitianSpace.levelDeltaForm_apply_eq_zero_of_mk_ne`: the class form vanishes
  off the class of `x`.
* `TauCeti.FramedHermitianSpace.doubleCosetClassSum_inner_levelDeltaForm`: the reproducing
  property `⟪δ_x(v), f⟫ = ⟪v, f(x)⟫` for the class sum.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

Adapted from `New.Rows.classForm` and `New.Rows.inner_classForm` in
`src/New/OneLift/TestedForms.lean` and from `New.deltaForm` and `New.mem_smoothFunctions_of_eigen`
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

/-- **Forms of an open level with a character of open kernel.** For an open subgroup `K` of
`G_f` and a character `χ` of `K` with open kernel, the forms of level `(K, χ)` are all the
coinduced functions with `φ(g k) = χ(k) φ(g)`: these are automatically smooth. -/
theorem algebraicModularFormsOfLevel_eq_weightSpace
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) (hχ : IsOpen (χ.ker : Set K)) :
    V.algebraicModularFormsOfLevel ρ K χ =
      weightSpace ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp K.subtype) χ := by
  have hopen : IsOpen (χ.ker.map K.subtype : Set (finiteAdelicUnitaryGroup E ι)) := by
    rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact hK.isOpenMap_subtypeVal _ hχ
  rw [algebraicModularFormsOfLevel_def]
  refine inf_eq_right.2 fun φ hφ ↦ (V.mem_algebraicModularForms_iff ρ).2
    ⟨⟨χ.ker.map K.subtype, hopen⟩, fun u hu g ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hu
  simpa only [Subgroup.coe_subtype, MonoidHom.mem_ker.1 hk, one_smul] using
    mem_weightSpace_coind_comp_subtype_iff.1 hφ k g

/-- **The class form** at a point `x` of `G_f`, for an open level `K` and a character `χ` with
open kernel: the linear map `v ↦ δ_x(v)` from `W` to the forms of level `(K, χ)`, where
`δ_x(v)(y) = ∑ χ(x⁻¹ γ y) • ρ(γ_∞)⁻¹ v` over the rational points `γ` with `x⁻¹ γ_f y ∈ K`. -/
noncomputable def levelDeltaForm (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hχ : IsOpen (χ.ker : Set K)) (x : finiteAdelicUnitaryGroup E ι) :
    W →ₗ[A] V.algebraicModularFormsOfLevel ρ K χ :=
  (LinearEquiv.ofEq _ _ (V.algebraicModularFormsOfLevel_eq_weightSpace ρ hK hχ).symm).toLinearMap ∘ₗ
    coindDeltaForm (V.coefficientRep ρ) V.finiteRationalEmbedding χ x

/-- The function underlying the class form is the delta form `Representation.coindDeltaFun`. -/
@[simp]
theorem levelDeltaForm_apply_val_val (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hχ : IsOpen (χ.ker : Set K)) (x : finiteAdelicUnitaryGroup E ι) (v : W) :
    (V.levelDeltaForm ρ hK hχ x v).val.val =
      coindDeltaFun (V.coefficientRep ρ) V.finiteRationalEmbedding χ x v := by
  simp only [levelDeltaForm, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, coindDeltaForm_apply_val_val]

/-- The class form at `x` vanishes off the class `Γ_{V,f} x K` of `x`. -/
theorem levelDeltaForm_apply_eq_zero_of_mk_ne
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι))) (hχ : IsOpen (χ.ker : Set K))
    {x y : finiteAdelicUnitaryGroup E ι} (v : W)
    (hy : DoubleCoset.mk V.finiteRationalPoints K y ≠ DoubleCoset.mk V.finiteRationalPoints K x) :
    (V.levelDeltaForm ρ hK hχ x v).val.val y = 0 := by
  rw [finiteRationalPoints_def] at hy
  rw [levelDeltaForm_apply_val_val]
  exact coindDeltaFun_eq_zero_of_mk_ne _ _ χ v hy

end Level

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
    [hx : Finite (mackeySubgroup x K V.finiteRationalPoints)] (v : W)
    (f : V.algebraicModularFormsOfLevel ρ K χ) :
    doubleCosetClassSum V.finiteRationalPoints K
        (fun g ↦ ⟪(V.levelDeltaForm ρ hK hχ x v).val.val g, f.val.val g⟫_𝕜) =
      ⟪v, f.val.val x⟫_𝕜 := by
  rw [finiteRationalPoints_def] at hx ⊢
  have hρ' : IsInvariantSesqForm (V.coefficientRep ρ) (innerₛₗ 𝕜) :=
    isInvariantSesqForm_iff.2 fun γ a b ↦ by rw [coefficientRep_apply, hρ.apply]
  exact doubleCosetClassSum_inner_coindDeltaForm V.finiteRationalEmbedding
    V.finiteRationalEmbedding_injective hρ' hχ₁ x v
    ⟨f.val, mem_weightSpace_coind_comp_subtype_iff.2
      ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 f.property).2⟩

end Inner

end TauCeti.FramedHermitianSpace
