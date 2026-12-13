/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Dual.Prod
import TauCeti.LinearAlgebra.Projection.BaseChange

/-!
# Partial Fourier transforms along a decomposition of an adelic vector space

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), let
`V` be a finite-dimensional `K`-vector space with a bilinear form `B`, and let `V = V₁ ⊕ V₂` be a
decomposition into complementary subspaces. Write `x = x₁ + x₂` for the decomposition of
`x ∈ V_𝔸 = 𝔸 ⊗[K] V` along `V_𝔸 = V₁_𝔸 ⊕ V₂_𝔸`. The **partial Fourier transform in the `V₂`
directions** is

`𝓕₂ f (x) = ∫_(V₂_𝔸) ψ (-B_𝔸 (z, x₂)) f (x₁ + z) dz` (`adeleTensorPartialFourier`),

the Fourier transform on `V₂_𝔸`, for the restriction of `B` to `V₂` and the self-dual measure of
`V₂_𝔸`, of the fibre `z ↦ f (x₁ + z)`, evaluated at `x₂`.

With no hypothesis on `B`:

* the fibres `z ↦ f (x₁ + z)` of `f ∈ S(V_𝔸)` lie in `S(V₂_𝔸)`
  (`comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat`);
* `𝓕₂` sends `f₁ (x₁) f₂ (x₂)` to `f₁ (x₁) f̂₂ (x₂)` (`adeleTensorPartialFourier_mul`).

When the restriction of `B` to `V₂` is nondegenerate:

* for a basis `c₁` of `V₁` and a basis `b₂` of `V₂`, `𝓕₂ f` read in the coordinates of `(c₁, b₂)` is
  the partial transform `adelePiPartialFourier` on `𝔸^ι × 𝔸^κ` of `f` read in the coordinates of
  `(c₁, c₂)`, where `c₂` is the dual basis of `b₂` for the restriction of `B` to `V₂`
  (`adeleTensorPartialFourier_comp_equivFun_symm`);
* `𝓕₂` preserves `S(V_𝔸)` (`adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat`);
* **partial inversion**: `𝓕₂ (𝓕₂ f) (x₁ + x₂) = f (x₁ - τ x₂)` on `S(V_𝔸)`, where
  `B (τ u) v = B v u` on `V₂` (`adeleTensorPartialFourier_adeleTensorPartialFourier`), so
  `𝓕₂ (𝓕₂ f) (x₁ + x₂) = f (x₁ - x₂)` when `B` is symmetric on `V₂`.

If `B` is nondegenerate and the decomposition is `B`-orthogonal, `B (V₁, V₂) = B (V₂, V₁) = 0`, then
for `f` integrable for the self-dual measure of `V_𝔸`, composing the partial transforms in the `V₂`
and in the `V₁` directions gives the full transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual
measure of `V_𝔸` (`adeleTensorPartialFourier_symm_adeleTensorPartialFourier`), so the two partial
transforms commute on such `f` (`adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm`).

## Main definitions

* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier`: the partial transform `𝓕₂` on `V_𝔸` in
  the `V₂` directions.

## Main results

* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_baseChange_subtype_add`: `𝓕₂` at `x₁ + x₂`.
* `TauCeti.GlobalNumberFields.comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat`: fibres of
  `f ∈ S(V_𝔸)` lie in `S(V₂_𝔸)`.
* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mul`: `𝓕₂` of a product.
* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_comp_equivFun_symm`: `𝓕₂` in coordinates.
* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat`: `𝓕₂`
  preserves `S(V_𝔸)`.
* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_adeleTensorPartialFourier`,
  `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_adeleTensorPartialFourier_of_isSymm`:
  partial Fourier inversion.
* `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier`: for a
  nondegenerate `B`, a `B`-orthogonal decomposition and integrable `f`, `𝓕₁ (𝓕₂ f)` is the Fourier
  transform of `f` on `V_𝔸`, and
  `TauCeti.GlobalNumberFields.adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm`:
  `𝓕₁ (𝓕₂ f) = 𝓕₂ (𝓕₁ f)` for integrable `f`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory Measure NumberField Submodule
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {V₁ V₂ : Submodule K V}

variable [FiniteDimensional K V]

/-! ### Fibres -/

/-- **Fibres of Schwartz–Bruhat functions along `V₂_𝔸`**: for `f ∈ S(V_𝔸)` and `x₁ ∈ V₁_𝔸`, the
fibre `z ↦ f (x₁ + z)` lies in `S(V₂_𝔸)`. -/
theorem comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat (h : IsCompl V₁ V₂)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) :
    (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] z)) ∈
      adeleTensorSchwartzBruhat K V₂ := by
  set c₁ := finBasis K V₁
  set c₂ := finBasis K V₂
  rw [mem_adeleTensorSchwartzBruhat_iff ((c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h))] at hf
  rw [mem_adeleTensorSchwartzBruhat_iff c₂]
  convert comp_sumElim_mem_adelePiSchwartzBruhat hf ((c₁.baseChange 𝔸[K]).equivFun a) using 1
  funext z
  simp only [comp_apply, Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim,
    LinearEquiv.symm_apply_apply]

/-! ### The definition -/

variable [MeasurableSpace (𝔸[K] ⊗[K] V₂)]

variable (K B) in
/-- **The partial Fourier transform in the `V₂` directions** on `V_𝔸`, for a decomposition
`V = V₁ ⊕ V₂`: writing `x = x₁ + x₂` along `V_𝔸 = V₁_𝔸 ⊕ V₂_𝔸`,
`𝓕₂ f (x) = ∫_(V₂_𝔸) ψ (-B_𝔸 (z, x₂)) f (x₁ + z) dz`, the transform of the fibre `z ↦ f (x₁ + z)`
on `V₂_𝔸` for the restriction of `B` to `V₂` and the self-dual measure of `V₂_𝔸`, at `x₂`. -/
def adeleTensorPartialFourier (h : IsCompl V₁ V₂) (f : 𝔸[K] ⊗[K] V → ℂ) (x : 𝔸[K] ⊗[K] V) : ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
    ((B.restrict V₂).baseChange 𝔸[K])
    (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) +
      V₂.subtype.baseChange 𝔸[K] z))
    ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x)

/-- The partial transform at `x₁ + x₂`, with `x₁ ∈ V₁_𝔸` and `x₂ ∈ V₂_𝔸`, is the transform on `V₂_𝔸`
of the fibre `z ↦ f (x₁ + z)` at `x₂`. -/
theorem adeleTensorPartialFourier_baseChange_subtype_add (h : IsCompl V₁ V₂) (f : 𝔸[K] ⊗[K] V → ℂ)
    (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h f
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
        ((B.restrict V₂).baseChange 𝔸[K])
        (fun z ↦ f (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] z)) y := by
  rw [adeleTensorPartialFourier]
  simp only [map_add, baseChange_projectionOnto_baseChange_subtype,
    baseChange_projectionOnto_baseChange_subtype_eq_zero, add_zero, zero_add]

/-- **The partial transform of a product**: for functions `f₁` on `V₁_𝔸` and `f₂` on `V₂_𝔸`, the
partial transform of `x ↦ f₁ (x₁) f₂ (x₂)` is `x ↦ f₁ (x₁) f̂₂ (x₂)`, where `f̂₂` is the transform
on `V₂_𝔸` for the restriction of `B` to `V₂` and the self-dual measure. No hypothesis on `f₁` or
`f₂` is needed. -/
theorem adeleTensorPartialFourier_mul (h : IsCompl V₁ V₂) (f₁ : 𝔸[K] ⊗[K] V₁ → ℂ)
    (f₂ : 𝔸[K] ⊗[K] V₂ → ℂ) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorPartialFourier K B h (fun x ↦ f₁ ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) *
        f₂ ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x)) x =
      f₁ ((V₁.projectionOnto V₂ h).baseChange 𝔸[K] x) *
        VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V₂)
          ((B.restrict V₂).baseChange 𝔸[K]) f₂
          ((V₂.projectionOnto V₁ h.symm).baseChange 𝔸[K] x) := by
  conv_lhs => rw [← baseChange_subtype_projectionOnto_add_eq_self h x]
  rw [adeleTensorPartialFourier_baseChange_subtype_add]
  simp only [map_add, baseChange_projectionOnto_baseChange_subtype,
    baseChange_projectionOnto_baseChange_subtype_eq_zero, add_zero, zero_add]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ f₂ _) _

/-! ### Coordinates -/

variable [TopologicalSpace (𝔸[K] ⊗[K] V₂)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V₂)]
  [BorelSpace (𝔸[K] ⊗[K] V₂)]

/-- **The partial transform in coordinates**: for a basis `c₁` of `V₁`, a basis `b₂` of `V₂` and
the dual basis `c₂` of `b₂` for the restriction of `B` to `V₂`, the partial transform `𝓕₂ f` read in
the coordinates of the basis `(c₁, b₂)` of `V` is the partial transform `adelePiPartialFourier` on
`𝔸^ι × 𝔸^κ` of `f` read in the coordinates of `(c₁, c₂)`. No integrability hypothesis is needed. -/
theorem adeleTensorPartialFourier_comp_equivFun_symm {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (h : IsCompl V₁ V₂) (hB₂ : (B.restrict V₂).Nondegenerate)
    (c₁ : Basis ι K V₁) (b₂ : Basis κ K V₂) (f : 𝔸[K] ⊗[K] V → ℂ) :
    adeleTensorPartialFourier K B h f ∘
        (((c₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm =
      adelePiPartialFourier K ι κ (f ∘ (((c₁.prod ((B.restrict V₂).dualBasis hB₂ b₂)).map
        (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm) := by
  funext t
  rw [← Sum.elim_comp_inl_inr t, comp_apply,
    Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁ b₂,
    adeleTensorPartialFourier_baseChange_subtype_add,
    fourierIntegral_baseChange_eq_adelePiFourier hB₂ b₂, LinearEquiv.apply_symm_apply,
    adelePiPartialFourier_sumElim]
  congr 1
  funext z
  simp only [comp_apply, Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁]

/-! ### Preservation and inversion -/

/-- **The partial transform preserves `S(V_𝔸)`** when the restriction of `B` to `V₂` is
nondegenerate. -/
theorem adeleTensorPartialFourier_mem_adeleTensorSchwartzBruhat (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    adeleTensorPartialFourier K B h f ∈ adeleTensorSchwartzBruhat K V := by
  classical
  set c₁ := finBasis K V₁
  set b₂ := finBasis K V₂
  rw [mem_adeleTensorSchwartzBruhat_iff ((c₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)),
    adeleTensorPartialFourier_comp_equivFun_symm h hB₂]
  exact adelePiPartialFourier_mem_adelePiSchwartzBruhat
    ((mem_adeleTensorSchwartzBruhat_iff _).1 hf)

/-- **Partial Fourier inversion on `S(V_𝔸)`**: if the restriction of `B` to `V₂` is nondegenerate
and `τ : V₂ → V₂` satisfies `B (τ u) v = B v u`, then `𝓕₂ (𝓕₂ f) (x₁ + x₂) = f (x₁ - τ x₂)` for
`f ∈ S(V_𝔸)`, `x₁ ∈ V₁_𝔸` and `x₂ ∈ V₂_𝔸`. -/
theorem adeleTensorPartialFourier_adeleTensorPartialFourier (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) {τ : V₂ →ₗ[K] V₂}
    (hτ : ∀ u v, B.restrict V₂ (τ u) v = B.restrict V₂ v u) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h f)
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      f (V₁.subtype.baseChange 𝔸[K] a - V₂.subtype.baseChange 𝔸[K] (τ.baseChange 𝔸[K] y)) := by
  simp_rw [adeleTensorPartialFourier_baseChange_subtype_add]
  rw [fourierIntegral_fourierIntegral_baseChange_of_transpose hB₂ hτ
    (comp_add_baseChange_subtype_mem_adeleTensorSchwartzBruhat h hf a), map_neg, ← sub_eq_add_neg]

/-- **Partial Fourier inversion for a form symmetric on `V₂`**: `𝓕₂ (𝓕₂ f) (x₁ + x₂) = f (x₁ - x₂)`
for `f ∈ S(V_𝔸)`. -/
theorem adeleTensorPartialFourier_adeleTensorPartialFourier_of_isSymm (h : IsCompl V₁ V₂)
    (hB₂ : (B.restrict V₂).Nondegenerate) (hsymm : (B.restrict V₂).IsSymm) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : 𝔸[K] ⊗[K] V₁) (y : 𝔸[K] ⊗[K] V₂) :
    adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h f)
        (V₁.subtype.baseChange 𝔸[K] a + V₂.subtype.baseChange 𝔸[K] y) =
      f (V₁.subtype.baseChange 𝔸[K] a - V₂.subtype.baseChange 𝔸[K] y) := by
  simpa using adeleTensorPartialFourier_adeleTensorPartialFourier h hB₂ (τ := LinearMap.id)
    (fun u v ↦ hsymm.eq u v) hf a y

/-! ### Composition -/

variable [TopologicalSpace (𝔸[K] ⊗[K] V₁)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V₁)]
  [MeasurableSpace (𝔸[K] ⊗[K] V₁)] [BorelSpace (𝔸[K] ⊗[K] V₁)]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **Composing the partial transforms gives the Fourier transform**: for a nondegenerate `B`, a
`B`-orthogonal decomposition `V = V₁ ⊕ V₂` (`B (V₁, V₂) = B (V₂, V₁) = 0`) and integrable `f`, the
partial transform in the `V₁` directions of the partial transform in the `V₂` directions of `f` is
the transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual measure of `V_𝔸`. -/
theorem adeleTensorPartialFourier_symm_adeleTensorPartialFourier (hB : B.Nondegenerate)
    (h : IsCompl V₁ V₂) (h₁₂ : V₂ ≤ V₁.orthogonalBilin B) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : Integrable f (adeleTensorSelfDualHaar K V)) :
    adeleTensorPartialFourier K B h.symm (adeleTensorPartialFourier K B h f) =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f := by
  classical
  have hB₁ := LinearMap.BilinForm.nondegenerate_restrict_of_le_orthogonalBilin hB h.symm h₁₂
  have hB₂ := LinearMap.BilinForm.nondegenerate_restrict_of_le_orthogonalBilin hB h h₂₁
  set c₁ := finBasis K V₁
  set c₂ := finBasis K V₂
  set b₁ := (B.restrict V₁).flip.dualBasis hB₁.flip c₁
  set b₂ := (B.restrict V₂).flip.dualBasis hB₂.flip c₂
  have hc₁ : (B.restrict V₁).dualBasis hB₁ b₁ = c₁ :=
    LinearMap.BilinForm.dualBasis_dualBasis_flip hB₁ c₁
  have hc₂ : (B.restrict V₂).dualBasis hB₂ b₂ = c₂ :=
    LinearMap.BilinForm.dualBasis_dualBasis_flip hB₂ c₂
  -- `(c₁, c₂)` is the `B`-dual basis of `(b₁, b₂)`.
  have hc : B.dualBasis hB ((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)) =
      (c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h) := by
    rw [LinearMap.BilinForm.dualBasis_prod_map_prodEquivOfIsCompl hB h h₁₂ h₂₁ hB₁ hB₂, hc₁, hc₂]
  have hF : Integrable (f ∘ (((c₁.prod c₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange
      𝔸[K]).equivFun.symm) (Measure.pi fun _ ↦ adeleSelfDualHaar K) :=
    (integrable_comp_equivFun_symm_iff _).2 hf
  funext x
  obtain ⟨t, rfl⟩ :=
    (((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)).baseChange 𝔸[K]).equivFun.symm.surjective x
  -- `f̂` in the coordinates of `(b₁, b₂)` is `adelePiFourier` of `f` in those of `(c₁, c₂)`;
  -- Fubini splits it into the partial transforms in the `ι` and the `κ` coordinates.
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB
      ((b₁.prod b₂).map (prodEquivOfIsCompl V₁ V₂ h)), hc, LinearEquiv.apply_symm_apply,
    ← Sum.elim_comp_inl_inr t, adelePiFourier_sumElim hF]
  -- The outer partial transform `𝓕₁` in the coordinates of `b₁`.
  rw [Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim, add_comm,
    adeleTensorPartialFourier_baseChange_subtype_add h.symm,
    fourierIntegral_baseChange_eq_adelePiFourier hB₁ b₁, hc₁, LinearEquiv.apply_symm_apply]
  -- The inner partial transform `𝓕₂` in the coordinates of `(c₁, b₂)`.
  congr 1
  funext w
  rw [comp_apply, add_comm,
    ← Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim h c₁ b₂ w,
    ← comp_apply (f := adeleTensorPartialFourier K B h f),
    adeleTensorPartialFourier_comp_equivFun_symm h hB₂, hc₂]

/-- **The partial transforms commute**: for a nondegenerate `B`, a `B`-orthogonal decomposition
`V = V₁ ⊕ V₂` and integrable `f`, `𝓕₁ (𝓕₂ f) = 𝓕₂ (𝓕₁ f)`, both being `f̂`. -/
theorem adeleTensorPartialFourier_symm_adeleTensorPartialFourier_comm (hB : B.Nondegenerate)
    (h : IsCompl V₁ V₂) (h₁₂ : V₂ ≤ V₁.orthogonalBilin B) (h₂₁ : V₁ ≤ V₂.orthogonalBilin B)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : Integrable f (adeleTensorSelfDualHaar K V)) :
    adeleTensorPartialFourier K B h.symm (adeleTensorPartialFourier K B h f) =
      adeleTensorPartialFourier K B h (adeleTensorPartialFourier K B h.symm f) := by
  rw [adeleTensorPartialFourier_symm_adeleTensorPartialFourier hB h h₁₂ h₂₁ hf]
  exact (adeleTensorPartialFourier_symm_adeleTensorPartialFourier hB h.symm h₂₁ h₁₂ hf).symm

end TauCeti.GlobalNumberFields
