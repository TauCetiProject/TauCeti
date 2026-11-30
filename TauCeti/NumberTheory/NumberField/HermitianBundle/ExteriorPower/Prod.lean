/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Top
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Prod
public import TauCeti.NumberTheory.NumberField.HermitianBundle.TensorProduct

/-!
# The determinant of an orthogonal sum of hermitian vector bundles

For hermitian vector bundles `E` and `F` over `Spec 𝓞 K`, of ranks `p` and `q`, the wedge
product `a ⊗ b ↦ a ∧ b` is an isometry

`det E ⊗ det F ≅ det (E ⊕ F)`.

The underlying `𝓞 K`-linear isomorphism `⋀ᵖ E ⊗ ⋀^q F ≃ ⋀^{p + q} (E × F)` is
`TauCeti.exteriorPower.wedgeTensorEquivOfFinrank`. It is an isometry because the Gram matrix of
the concatenated family `(x₁, 0), …, (x_p, 0), (0, y₁), …, (0, y_q)` for the orthogonal sum
metric is block diagonal, with blocks the Gram matrices of the `xᵢ` and of the `yⱼ`, so its
determinant is the product of theirs:

`(⋀ⁿ (h ⊕ h'))_σ(x ∧ y, x' ∧ y') = (⋀ᵖ h)_σ(x, x') (⋀^q h')_σ(y, y')`.

The identity of forms holds for all degrees `p + q = n` and arbitrary modules
(`TauCeti.HermitianMetric.exteriorPower_prod_form_wedgeTensor`); only bijectivity of the wedge
product uses that `p` and `q` are the ranks.

## Main definitions

* `TauCeti.HermitianMetric.isometryEquivWedgeTensor`: for finitely generated projective `E` and
  `F` of ranks `p` and `q`, the isometry `⋀ᵖ h ⊗ ⋀^q h' ≅ ⋀^{p + q} (h ⊕ h')`.
* `TauCeti.HermitianBundle.isometryEquivDetProd`: the isometry `det E ⊗ det F ≅ det (E ⊕ F)`.

## Main results

* `TauCeti.HermitianMetric.exteriorPower_prod_form_wedgeTensor`: the wedge product multiplies
  the exterior power forms.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616,
  §2.1.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K : Type*} [Field K]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- The Gram matrix of a concatenated family `(x₁, 0), …, (x_p, 0), (0, y₁), …, (0, y_q)` for the
orthogonal sum metric is block diagonal, so its determinant is the product of the Gram
determinants of the two families. -/
private theorem det_prod_form_append (σ : K →+* ℂ) {p q : ℕ} (u u' : Fin p → E)
    (v v' : Fin q → F) :
    (Matrix.of fun i j ↦ (h.prod h').form σ
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u) (LinearMap.inr (𝓞 K) E F ∘ v) i)
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u') (LinearMap.inr (𝓞 K) E F ∘ v') j)).det =
      (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ u i) (1 ⊗ₜ u' j)).det *
        (Matrix.of fun i j ↦ h'.form σ (1 ⊗ₜ v i) (1 ⊗ₜ v' j)).det := by
  have hmat : (Matrix.of fun i j ↦ (h.prod h').form σ
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u) (LinearMap.inr (𝓞 K) E F ∘ v) i)
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u') (LinearMap.inr (𝓞 K) E F ∘ v') j)) =
      (Matrix.fromBlocks (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ u i) (1 ⊗ₜ u' j)) 0 0
        (Matrix.of fun i j ↦ h'.form σ (1 ⊗ₜ v i) (1 ⊗ₜ v' j))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;>
      simp
  rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- **The wedge product multiplies the exterior power forms**: for the orthogonal sum metric,
`(⋀ⁿ (h ⊕ h'))_σ(x ∧ y, x' ∧ y') = (⋀ᵖ h)_σ(x, x') (⋀^q h')_σ(y, y')` for `x, x' ∈ ⋀ᵖ E` and
`y, y' ∈ ⋀^q F`, `p + q = n`. -/
theorem exteriorPower_prod_form_wedgeTensor (σ : K →+* ℂ) {p q n : ℕ} (hpq : p + q = n)
    (x x' : ⋀[𝓞 K]^p E) (y y' : ⋀[𝓞 K]^q F) :
    ((h.prod h').exteriorPower n).form σ
        (1 ⊗ₜ exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq (x ⊗ₜ y))
        (1 ⊗ₜ exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq (x' ⊗ₜ y')) =
      (h.exteriorPower p).form σ (1 ⊗ₜ x) (1 ⊗ₜ x') *
        (h'.exteriorPower q).form σ (1 ⊗ₜ y) (1 ⊗ₜ y') := by
  subst hpq
  induction _root_.exteriorPower.mem_span_ιMulti x using Submodule.span_induction
    generalizing x' y y' with
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, LinearMap.add_apply, h₁,
      h₂, add_mul]
  | smul c _ _ hx =>
    simp only [← TensorProduct.smul_tmul', map_smul, Codomain.tmul_smul, LinearMap.map_smulₛₗ₂,
      smul_eq_mul, hx]
    ring
  | mem _ hx =>
  obtain ⟨u, rfl⟩ := hx
  induction _root_.exteriorPower.mem_span_ιMulti x' using Submodule.span_induction
    generalizing y y' with
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, h₁, h₂, add_mul]
  | smul c _ _ hx =>
    simp only [← TensorProduct.smul_tmul', map_smul, Codomain.tmul_smul, smul_eq_mul, hx]
    ring
  | mem _ hx =>
  obtain ⟨u', rfl⟩ := hx
  induction _root_.exteriorPower.mem_span_ιMulti y using Submodule.span_induction
    generalizing y' with
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | smul c _ _ hy =>
    rw [TensorProduct.tmul_smul, map_smul]
    simp only [Codomain.tmul_smul, LinearMap.map_smulₛₗ₂, smul_eq_mul, hy]
    ring
  | mem _ hy =>
  obtain ⟨v, rfl⟩ := hy
  induction _root_.exteriorPower.mem_span_ιMulti y' using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, mul_add]
  | smul c _ _ hy =>
    rw [TensorProduct.tmul_smul, map_smul]
    simp only [Codomain.tmul_smul, map_smul, smul_eq_mul, hy]
    ring
  | mem _ hy =>
  obtain ⟨v', rfl⟩ := hy
  simp only [exteriorPower.wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id,
    exteriorPower_form_tmul_ιMulti]
  exact h.det_prod_form_append h' σ u u' v v'

variable [Module.Finite (𝓞 K) E] [Module.Projective (𝓞 K) E] [Module.Finite (𝓞 K) F]
  [Module.Projective (𝓞 K) F]

/-- For finitely generated projective `E` and `F` of ranks `p` and `q`, the wedge product
`a ⊗ b ↦ a ∧ b` is an isometry `⋀ᵖ h ⊗ ⋀^q h' ≅ ⋀ⁿ (h ⊕ h')`, `n = p + q`: the determinant of
an orthogonal sum is the tensor product of the determinants. -/
def isometryEquivWedgeTensor {p q n : ℕ} (hp : Module.finrank (𝓞 K) E = p)
    (hq : Module.finrank (𝓞 K) F = q) (hpq : p + q = n) :
    IsometryEquiv ((h.exteriorPower p).tmul (h'.exteriorPower q))
      ((h.prod h').exteriorPower n) where
  toLinearEquiv := exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) E F hp hq hpq
  form_tmul σ := form_tmul_map_eq_of_tmul_tmul _ σ fun x x' y y' ↦ by
    simp only [LinearEquiv.coe_coe, exteriorPower.wedgeTensorEquivOfFinrank_apply,
      exteriorPower_prod_form_wedgeTensor, tmul_form_tmul_tmul]

@[simp]
theorem isometryEquivWedgeTensor_apply {p q n : ℕ} (hp : Module.finrank (𝓞 K) E = p)
    (hq : Module.finrank (𝓞 K) F = q) (hpq : p + q = n) (t : ⋀[𝓞 K]^p E ⊗[𝓞 K] ⋀[𝓞 K]^q F) :
    h.isometryEquivWedgeTensor h' hp hq hpq t = exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq t :=
  exteriorPower.wedgeTensorEquivOfFinrank_apply hp hq hpq t

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- **The determinant of an orthogonal sum**: the wedge product is an isometry
`det E ⊗ det F ≅ det (E ⊕ F)`. -/
def isometryEquivDetProd (E F : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv (E.det.tmul F.det).metric (E.prod F).det.metric :=
  E.metric.isometryEquivWedgeTensor F.metric (rank_def E).symm (rank_def F).symm
    (rank_prod E F).symm

/-- The isometry `det E ⊗ det F ≅ det (E ⊕ F)` sends `a ⊗ b` to `a ∧ b`. -/
theorem isometryEquivDetProd_apply (E F : HermitianBundle.{u, v} K)
    (t : ⋀[𝓞 K]^E.rank E ⊗[𝓞 K] ⋀[𝓞 K]^F.rank F) :
    E.isometryEquivDetProd F t =
      exteriorPower.wedgeTensor (𝓞 K) E F E.rank F.rank (E.prod F).rank
        (rank_prod E F).symm t :=
  HermitianMetric.isometryEquivWedgeTensor_apply _ _ _ _ _ t

end HermitianBundle

end TauCeti
