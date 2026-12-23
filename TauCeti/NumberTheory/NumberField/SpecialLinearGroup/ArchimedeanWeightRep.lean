/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding
public import TauCeti.NumberTheory.NumberField.SpecialLinearGroup.WeightRep
import TauCeti.LinearAlgebra.PiTensorProduct.Sigma

/-!
# The algebraic coefficient systems as representations of `∏_v SL₂(F_v)`

Let `F` be a number field. The algebraic coefficient system of an archimedean weight `κ` is a
representation of the archimedean group `SL₂(F_∞) = ∏_v SL₂(F_v)`, the product over the infinite
places `v` of `F`:
`V_κ = ⨂_{v real} Sym^{κ_v - 2}(ℂ²) ⊗ ⨂_{v complex} (Sym^{n_v}(ℂ²) ⊗ conj Sym^{n_v}(ℂ²))`, with
`n_v = κ_v / 2 - 1`. Here `SL₂(F_v)` acts on the factor at a real place through `F_v ≅ ℝ ⊂ ℂ`,
and at a complex place through the identification `F_v ≅ ℂ` on the first factor and its complex
conjugate on the second.

Indexing the factors by the complex embeddings `σ` of `F`, each of which induces one place
`v = mk σ` and extends to `F_v` (`NumberField.InfinitePlace.Completion.extensionEmbeddingOf`), the
factor at `v` is `⨂_{σ ↦ v} Sym^{t_σ}(ℂ²)` with `SL₂(F_v)` acting on the factor at `σ` through the
extension of `σ`, where `t` is the embedding tuple of `κ`. A real place is induced by one embedding
and a complex place by a conjugate pair, so this is `V_κ`. The construction makes sense for every
tuple `t` of exponents, admissible or not, and gives the representation
`TauCeti.archimedeanWeightRep F t`.

Through the diagonal embedding `SL₂(𝓞_F) → ∏_v SL₂(F_v)` the extension of `σ` restricts to `σ`
itself, so the restriction of `TauCeti.archimedeanWeightRep F t` to a subgroup `Γ ≤ SL₂(𝓞_F)` is
the coefficient system `TauCeti.weightRep Γ t`, on which `Γ` acts on the factor at `σ` through `σ`
(`TauCeti.weightRepIsoRes`). In particular `weightRep Γ κ.embeddingTuple` is the restriction of
`V_κ` to `Γ`, so that the group cohomology `H^i(Γ, weightRep Γ κ.embeddingTuple)` is the
cohomology of the arithmetic quotient with coefficients in `V_κ`.

## Main definitions

* `TauCeti.archimedeanEmbedding n F`: the diagonal embedding `SL_n(F) → ∏_v SL_n(F_v)`.
* `TauCeti.completionStdRep v σ`: `SL₂(F_v)` acting on `ℂ²` through the extension of `σ` to `F_v`.
* `TauCeti.placeWeightRep v t`: the factor `⨂_{σ ↦ v} Sym^{t_σ}(ℂ²)` at `v`, a representation of
  `SL₂(F_v)`.
* `TauCeti.archimedeanWeightRep F t`: the representation `⨂_v ⨂_{σ ↦ v} Sym^{t_σ}(ℂ²)` of
  `∏_v SL₂(F_v)`; at the embedding tuple of `κ` it is `V_κ`.

## Main results

* `TauCeti.completionStdRep_archimedeanEmbedding`: on the image of `SL₂(𝓞_F)`, the standard
  representation through the extension of `σ` is the standard representation through `σ`.
* `TauCeti.weightRepIsoRes`: `weightRep Γ t` is isomorphic to the restriction of
  `archimedeanWeightRep F t` to `Γ` through the diagonal embedding.
* `TauCeti.finrank_archimedeanWeightRep`: `dim V_t = ∏_σ (t_σ + 1)`.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §1.
* S. Marshall, *Bounds for the multiplicities of cohomological automorphic forms on `GL₂`*, Ann.
  of Math. (2) 175 (2012), 1629–1651, §2.1.
-/

public section

open Matrix NumberField NumberField.InfinitePlace
open scoped MatrixGroups TensorProduct

namespace TauCeti

variable {F : Type*} [Field F]

/-! ### The diagonal embedding into the archimedean group -/

/-- The diagonal embedding `SL_n(F) → ∏_v SL_n(F_v)` of `SL_n(F)` into the product of the groups
`SL_n(F_v)` over the infinite places `v` of `F`, whose component at `v` maps the entries of a
matrix into the completion `F_v`. -/
noncomputable def archimedeanEmbedding (n : Type*) [Fintype n] [DecidableEq n] (F : Type*)
    [Field F] :
    SpecialLinearGroup n F →* ∀ v : InfinitePlace F, SpecialLinearGroup n v.Completion :=
  MonoidHom.pi fun v ↦ SpecialLinearGroup.map (algebraMap F v.Completion)

/-- The entries of the component at `v` of the diagonal embedding are the images in `F_v` of the
entries of the matrix. -/
@[simp]
theorem coe_archimedeanEmbedding_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : SpecialLinearGroup n F) (v : InfinitePlace F) (i j : n) :
    (archimedeanEmbedding n F g v : Matrix n n v.Completion) i j =
      algebraMap F v.Completion ((g : Matrix n n F) i j) :=
  (rfl)

/-! ### The factor at an infinite place -/

/-- The standard representation on `ℂ²` of `SL₂(F_v)` through the complex embedding `σ`: a matrix
acts by the matrix obtained by applying the extension of `σ` to `F_v` to its entries. This is
meaningful when `σ` induces `v`; then on the image of `SL₂(𝓞_F)` it is the standard representation
through `σ` (`TauCeti.completionStdRep_archimedeanEmbedding`). -/
noncomputable def completionStdRep (v : InfinitePlace F) (σ : F →+* ℂ) :
    SL(2, v.Completion) →* GL (Fin 2) ℂ :=
  SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (Completion.extensionEmbeddingOf v σ))

/-- The entries of `completionStdRep v σ g` are the images of the entries of `g` under the
extension of `σ` to `F_v`. -/
@[simp]
theorem coe_completionStdRep_apply (v : InfinitePlace F) (σ : F →+* ℂ) (g : SL(2, v.Completion))
    (i j : Fin 2) :
    (completionStdRep v σ g : Matrix (Fin 2) (Fin 2) ℂ) i j =
      Completion.extensionEmbeddingOf v σ ((g : Matrix (Fin 2) (Fin 2) v.Completion) i j) :=
  (rfl)

/-- **The extension of `σ` restricts to `σ`.** For a subgroup `Γ ≤ SL₂(𝓞_F)` and a complex
embedding `σ` inducing `v`, the standard representation of `SL₂(F_v)` through the extension of `σ`,
evaluated at the component at `v` of the diagonal image of `γ ∈ Γ`, is the standard representation
of `Γ` through `σ`. -/
theorem completionStdRep_archimedeanEmbedding {Γ : Subgroup SL(2, 𝓞 F)} {v : InfinitePlace F}
    {σ : F →+* ℂ} (h : mk σ = v) (γ : Γ) :
    completionStdRep v σ
        (archimedeanEmbedding (Fin 2) F (SpecialLinearGroup.map (algebraMap (𝓞 F) F) γ) v) =
      embeddingStdRep σ Γ γ := by
  ext i j
  simp [Completion.extensionEmbeddingOf_algebraMap h]

/-- The factor of the algebraic coefficient system of weight `t` at the infinite place `v`: the
representation `⨂_{σ ↦ v} Sym^{t_σ}(ℂ²)` of `SL₂(F_v)`, a tensor product over the complex
embeddings `σ` inducing `v`, on whose factor at `σ` the group acts through the extension of `σ` to
`F_v`. At a real place it is `Sym^{t_σ}(ℂ²)` for the one embedding `σ` of `v`; at a complex place
it is `Sym^{t_σ}(ℂ²) ⊗ conj Sym^{t_τ}(ℂ²)` for the conjugate pair `σ, τ = conj σ` of embeddings
of `v` (`NumberField.InfinitePlace.Completion.extensionEmbeddingOf_conjugate`). -/
@[expose]
noncomputable def placeWeightRep (v : InfinitePlace F) (t : (F →+* ℂ) → ℕ) :
    Rep ℂ SL(2, v.Completion) :=
  Rep.of (X := ⨂[ℂ] σ : {σ : F →+* ℂ // mk σ = v}, Sym[ℂ]^(t σ) (Fin 2 → ℂ))
    (Representation.piTensorProduct fun σ : {σ : F →+* ℂ // mk σ = v} ↦
      (symPowerRep ℂ 2 (t σ)).comp (completionStdRep v σ))

/-- An element `g` of `SL₂(F_v)` acts on a pure tensor `⨂_σ w_σ` of the factor at `v` by
`⨂_σ Sym^{t_σ}(σ(g)) w_σ`, where `σ(g)` applies the extension of `σ` to `F_v` to the entries. -/
@[simp]
theorem placeWeightRep_ρ_apply_tprod (v : InfinitePlace F) (t : (F →+* ℂ) → ℕ)
    (g : SL(2, v.Completion))
    (w : ∀ σ : {σ : F →+* ℂ // mk σ = v}, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) :
    (placeWeightRep v t).ρ g (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ fun σ : {σ : F →+* ℂ // mk σ = v} ↦
        symPowerRep ℂ 2 (t σ) (completionStdRep v σ g) (w σ) :=
  Representation.piTensorProduct_apply_tprod _ g w

/-! ### The coefficient system as a representation of `∏_v SL₂(F_v)` -/

variable (F) in
/-- The algebraic coefficient system `V_t = ⨂_v ⨂_{σ ↦ v} Sym^{t_σ}(ℂ²)` of weight `t` as a
representation of the archimedean group `∏_v SL₂(F_v)`, which acts on the factor at the infinite
place `v` through its component at `v` (`TauCeti.placeWeightRep`). At the embedding tuple of an
archimedean weight `κ` this is
`V_κ = ⨂_{v real} Sym^{κ_v - 2}(ℂ²) ⊗ ⨂_{v complex} (Sym^{n_v}(ℂ²) ⊗ conj Sym^{n_v}(ℂ²))`, with
`n_v = κ_v / 2 - 1`. -/
@[expose]
noncomputable def archimedeanWeightRep (t : (F →+* ℂ) → ℕ) :
    Rep ℂ (∀ v : InfinitePlace F, SL(2, v.Completion)) :=
  Rep.of (X := ⨂[ℂ] v : InfinitePlace F, placeWeightRep v t)
    (Representation.piTensorProduct fun v ↦ (placeWeightRep v t).ρ.comp (Pi.evalMonoidHom _ v))

/-- An element `g` of `∏_v SL₂(F_v)` acts on a pure tensor `⨂_v w_v` by its components:
`⨂_v g_v w_v`. -/
@[simp]
theorem archimedeanWeightRep_ρ_apply_tprod (t : (F →+* ℂ) → ℕ)
    (g : ∀ v : InfinitePlace F, SL(2, v.Completion))
    (w : ∀ v : InfinitePlace F, placeWeightRep v t) :
    (archimedeanWeightRep F t).ρ g (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ fun v ↦ (placeWeightRep v t).ρ (g v) (w v) :=
  Representation.piTensorProduct_apply_tprod _ g w

variable [NumberField F] (t : (F →+* ℂ) → ℕ)

/-- Regrouping the factors of `V_t` along the places they induce: the linear isomorphism
`⨂_v ⨂_{σ ↦ v} Sym^{t_σ}(ℂ²) ≃ ⨂_σ Sym^{t_σ}(ℂ²)`. -/
noncomputable def archimedeanWeightRepEquiv :
    archimedeanWeightRep F t ≃ₗ[ℂ] ⨂[ℂ] σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ) :=
  (PiTensorProduct.sigmaEquiv
      (M := fun (v : InfinitePlace F) (σ : {σ : F →+* ℂ // mk σ = v}) ↦
        Sym[ℂ]^(t σ) (Fin 2 → ℂ))).trans
    (PiTensorProduct.reindex ℂ (fun p : Σ v : InfinitePlace F, {σ : F →+* ℂ // mk σ = v} ↦
      Sym[ℂ]^(t p.2) (Fin 2 → ℂ)) (Equiv.sigmaFiberEquiv mk))

/-- The regrouping sends a tensor of pure tensors `⨂_v ⨂_{σ ↦ v} w_{v,σ}` to the pure tensor
`⨂_σ w_{mk σ, σ}`. -/
@[simp]
theorem archimedeanWeightRepEquiv_tprod
    (w : ∀ v : InfinitePlace F, ∀ σ : {σ : F →+* ℂ // mk σ = v}, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) :
    archimedeanWeightRepEquiv t
        (PiTensorProduct.tprod ℂ fun v ↦ PiTensorProduct.tprod ℂ (w v)) =
      PiTensorProduct.tprod ℂ fun σ ↦ w (mk σ) ⟨σ, rfl⟩ := by
  -- the regrouping is the Sigma regrouping followed by reindexing along the fibres of `mk`
  exact (congrArg (PiTensorProduct.reindex ℂ _ (Equiv.sigmaFiberEquiv mk))
    (PiTensorProduct.sigmaEquiv_tprod (R := ℂ) w)).trans (PiTensorProduct.reindex_tprod _ _)

/-- The regrouping intertwines the action of the diagonal image of `γ ∈ Γ` on `V_t` with the
action of `γ` on `weightRep Γ t`. -/
theorem archimedeanWeightRepEquiv_ρ_archimedeanEmbedding {Γ : Subgroup SL(2, 𝓞 F)} (γ : Γ)
    (x : archimedeanWeightRep F t) :
    archimedeanWeightRepEquiv t ((archimedeanWeightRep F t).ρ
        (archimedeanEmbedding (Fin 2) F (SpecialLinearGroup.map (algebraMap (𝓞 F) F) γ)) x) =
      (weightRep Γ t).ρ γ (archimedeanWeightRepEquiv t x) := by
  have H : (archimedeanWeightRepEquiv t).toLinearMap ∘ₗ (archimedeanWeightRep F t).ρ
        (archimedeanEmbedding (Fin 2) F (SpecialLinearGroup.map (algebraMap (𝓞 F) F) γ)) =
      (weightRep Γ t).ρ γ ∘ₗ (archimedeanWeightRepEquiv t).toLinearMap := by
    refine PiTensorProduct.ext_sigma_tprod fun w ↦ ?_
    -- `γ` acts on each place factor, then on each embedding factor, through its image at `σ`
    have hplace : (fun v ↦ (placeWeightRep v t).ρ (archimedeanEmbedding (Fin 2) F
          (SpecialLinearGroup.map (algebraMap (𝓞 F) F) γ) v) (PiTensorProduct.tprod ℂ (w v))) =
        fun v ↦ PiTensorProduct.tprod ℂ fun σ : {σ : F →+* ℂ // mk σ = v} ↦
          symPowerRep ℂ 2 (t σ) (embeddingStdRep σ Γ γ) (w v σ) :=
      funext fun v ↦ (placeWeightRep_ρ_apply_tprod v t _ (w v)).trans <|
        congrArg (PiTensorProduct.tprod ℂ) <| funext fun σ ↦ by
          rw [completionStdRep_archimedeanEmbedding σ.property]
    exact ((congrArg (archimedeanWeightRepEquiv t)
      ((archimedeanWeightRep_ρ_apply_tprod t _ _).trans (congrArg _ hplace))).trans
        (archimedeanWeightRepEquiv_tprod t _)).trans
      ((weightRep_ρ_apply_tprod Γ t γ _).symm.trans
        (congrArg ((weightRep Γ t).ρ γ) (archimedeanWeightRepEquiv_tprod t w).symm))
  exact LinearMap.congr_fun H x

/-- **The coefficient system on `Γ` is the restriction of `V_t`.** For a subgroup
`Γ ≤ SL₂(𝓞_F)`, the coefficient system `weightRep Γ t = ⨂_σ Sym^{t_σ}(ℂ²)`, on which `Γ` acts
on the factor at `σ` through `σ`, is isomorphic to the restriction of the representation
`archimedeanWeightRep F t` of `∏_v SL₂(F_v)` to `Γ` through the diagonal embedding. At the
embedding tuple of an archimedean weight `κ`, `weightRep Γ κ.embeddingTuple` is the restriction of
`V_κ` to `Γ`. -/
noncomputable def weightRepIsoRes (Γ : Subgroup SL(2, 𝓞 F)) :
    weightRep Γ t ≅
      Rep.res ((archimedeanEmbedding (Fin 2) F).comp
        ((SpecialLinearGroup.map (algebraMap (𝓞 F) F)).comp Γ.subtype))
        (archimedeanWeightRep F t) :=
  (Rep.mkIso (Representation.Equiv.mk (archimedeanWeightRepEquiv t) fun γ ↦
    LinearMap.ext fun x ↦ archimedeanWeightRepEquiv_ρ_archimedeanEmbedding t γ x)).symm

/-- The isomorphism `TauCeti.weightRepIsoRes` sends a pure tensor `⨂_σ w_σ` of `weightRep Γ t` to
the tensor of pure tensors `⨂_v ⨂_{σ ↦ v} w_σ`. -/
theorem weightRepIsoRes_hom_hom_tprod (Γ : Subgroup SL(2, 𝓞 F))
    (w : ∀ σ : F →+* ℂ, Sym[ℂ]^(t σ) (Fin 2 → ℂ)) :
    (weightRepIsoRes t Γ).hom.hom (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (s := fun v ↦ placeWeightRep v t) fun v ↦
        PiTensorProduct.tprod ℂ fun σ : {σ : F →+* ℂ // mk σ = v} ↦ w σ := by
  refine (archimedeanWeightRepEquiv t).symm_apply_eq.2 ?_
  rw [archimedeanWeightRepEquiv_tprod]

/-- The coefficient system `V_t` of `∏_v SL₂(F_v)` has dimension `∏_σ (t_σ + 1)`. -/
@[simp]
theorem finrank_archimedeanWeightRep :
    Module.finrank ℂ (archimedeanWeightRep F t) = ∏ σ, (t σ + 1) := by
  -- the regrouped space is the carrier of `weightRep Γ t` for any `Γ`, say `Γ = ⊤`
  exact (archimedeanWeightRepEquiv t).finrank_eq.trans (finrank_weightRep ⊤ t)

end TauCeti
