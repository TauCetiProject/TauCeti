/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RingAction
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
public import TauCeti.AlgebraicGeometry.VectorBundle.Retract
public import TauCeti.CategoryTheory.Idempotents.OrthogonalFamily
public import TauCeti.NumberTheory.NumberField.EmbeddingSplitting

/-!
# Embedding eigensheaves

Let `L` be a number field with discriminant `d_L`, let `K` be a field of characteristic zero
receiving all `[L : ℚ]` embeddings of `L`, such as a Galois closure of `L`, and let `S` be a scheme
over `𝓞 K` on which `d_L` is a unit, that is, an `𝓞 K[1/d_L]`-scheme. An `𝒪_S`-module `M` with an
action of `𝓞 L`, a ring homomorphism `act : 𝓞 L →+* End M`, is then canonically the direct sum

`M = ⨁_{σ : L →+* K} M(σ)`,

where `M(σ)` is the largest submodule of `M` on which `𝓞 L` acts through `σ`. The summands are cut
out by the idempotents of `Γ(S, ⊤) ⊗ 𝓞 L` at the embeddings
(`TauCeti.NumberField.embeddingIdempotent`). No quasi-coherence is needed for the splitting; if `M`
is quasi-coherent, or finite locally free, then so is every `M(σ)`. The splitting is functorial in
`𝓞 L`-equivariant morphisms and commutes with pullback along morphisms of `𝓞 K`-schemes.

This is the sheaf form of `TauCeti.NumberField.isInternal_embeddingEigenspace`.

## Main definitions

* `AlgebraicGeometry.Scheme.embeddingGlobalSection S σ`: the ring homomorphism
  `𝓞 L →+* Γ(S, ⊤)` at an embedding `σ`. That `𝓞 L` acts through `σ` on the image of `f : N ⟶ M` is
  `ActsThrough act (embeddingGlobalSection S σ) f`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigenIdempotent`: the idempotent of `End M` at `σ`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheaf`: the direct summand `M(σ)`, with
  inclusion `embeddingEigensheafι` and projection `embeddingEigensheafπ`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheafMap`: functoriality in equivariant
  morphisms, and `embeddingEigensheafIso` for equivariant isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.pullbackEmbeddingEigensheafIso`: `f^* (M(σ)) ≅ (f^* M)(σ)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheafBiconeIsBilimit`: `M` is the biproduct of
  the `M(σ)`.
* `AlgebraicGeometry.Scheme.Modules.exists_comp_embeddingEigensheafι_iff`: a morphism to `M`
  factors through `M(σ)` if and only if `𝓞 L` acts on it through `σ`.
* `AlgebraicGeometry.Scheme.Modules.mem_range_embeddingEigensheafι_app_iff`: the sections of
  `M(σ)` are the sections of `M` on which `𝓞 L` acts through `σ`.
* `AlgebraicGeometry.Scheme.Modules.eq_embeddingEigenIdempotent_of_sum_eq_id`: the splitting is
  unique.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_embeddingEigensheaf`: `M` is
  finite locally free if and only if all the summands are.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4, §1.1,
  the splitting of `O_L ⊗ R`, p. 6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry NumberField TauCeti TauCeti.NumberField
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {L : Type*} {K : Type u} [Field L] [Field K]
variable {S : Scheme.{u}} [S.Over (Spec (.of (𝓞 K)))]

section Action

variable (S) in
/-- The global function `σ(ℓ)` on a scheme over `𝓞 K`, for an embedding `σ : L →+* K` and an
algebraic integer `ℓ` of `L`. -/
def _root_.AlgebraicGeometry.Scheme.embeddingGlobalSection (σ : L →+* K) : 𝓞 L →+* Γ(S, ⊤) :=
  letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  embeddingRingHom L K Γ(S, ⊤) σ

/-- `TauCeti.NumberField.embeddingRingHom` on the global sections of a scheme over `𝓞 K` is the
global function `σ(ℓ)`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.embeddingRingHom_eq_embeddingGlobalSection (σ : L →+* K) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    embeddingRingHom L K Γ(S, ⊤) σ = embeddingGlobalSection S σ :=
  (rfl)

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.embeddingGlobalSection_apply (σ : L →+* K) (ℓ : 𝓞 L) :
    embeddingGlobalSection S σ ℓ =
      baseRingToGlobalSections (𝓞 K) S (RingOfIntegers.mapRingHom σ ℓ) := by
  rw [embeddingGlobalSection, embeddingRingHom_apply, RingHom.algebraMap_toAlgebra]

/-- `TauCeti.NumberField.embeddingRingHom` on the functions on an open `U` of a scheme over `𝓞 K` is
the restriction to `U` of the global function `σ(ℓ)`. -/
theorem _root_.AlgebraicGeometry.Scheme.embeddingRingHom_apply_eq_map_embeddingGlobalSection
    (U : S.Opens) (σ : L →+* K) (ℓ : 𝓞 L) :
    letI := S.algebraOfOver (𝓞 K) U
    embeddingRingHom L K Γ(S, U) σ ℓ =
      S.presheaf.map U.leTop.op (embeddingGlobalSection S σ ℓ) := by
  let := S.algebraOfOver (𝓞 K) U
  rw [embeddingRingHom_apply, embeddingGlobalSection_apply,
    Scheme.algebraMap_eq_baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app,
    CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]

/-- Pulling back the global function `σ(ℓ)` along a morphism over `𝓞 K` gives `σ(ℓ)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.appTop_embeddingGlobalSection {T : Scheme.{u}}
    [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))] (σ : L →+* K) (ℓ : 𝓞 L) :
    f.appTop (embeddingGlobalSection S σ ℓ) = embeddingGlobalSection T σ ℓ := by
  rw [embeddingGlobalSection_apply, embeddingGlobalSection_apply,
    f.appTop_baseRingToGlobalSections]

variable {M N : S.Modules}

/-- Evaluation at `σ` on the global sections of a scheme over `𝓞 K` is the ring homomorphism
`s ⊗ ℓ ↦ s σ(ℓ)`, in the form that `ActsThrough.comp_tensorToEnd` takes. -/
private theorem embeddingEval_tmul_eq_mul (σ : L →+* K) (s : Γ(S, ⊤)) (ℓ : 𝓞 L) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    (embeddingEval L K Γ(S, ⊤) σ : Γ(S, ⊤) ⊗[ℤ] 𝓞 L →+* Γ(S, ⊤)) (s ⊗ₜ ℓ) =
      s * embeddingGlobalSection S σ ℓ := by
  rw [RingHom.coe_coe, embeddingEval_tmul, embeddingRingHom_eq_embeddingGlobalSection]

/-- If `𝓞 L` acts through `σ` on `f : N ⟶ M`, then `t : Γ(S, ⊤) ⊗ 𝓞 L` acts on `f` as the scalar
`σ(t)`. -/
theorem ActsThrough.comp_tensorToEnd_embeddingEval {act : 𝓞 L →+* End M} {σ : L →+* K} {f : N ⟶ M}
    (hf : ActsThrough act (embeddingGlobalSection S σ) f) (t : Γ(S, ⊤) ⊗[ℤ] 𝓞 L) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    f ≫ (tensorToEnd act t).asHom =
      N.globalSectionsSmul (embeddingEval L K Γ(S, ⊤) σ t) ≫ f := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  exact hf.comp_tensorToEnd (embeddingEval_tmul_eq_mul σ) t

/-- If `𝓞 L` acts through `σ` on a morphism, it acts through `σ` on its pullback along a morphism
over `𝓞 K`. -/
theorem ActsThrough.pullback_embeddingGlobalSection {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))]
    {act : 𝓞 L →+* End M} {σ : L →+* K} {g : N ⟶ M}
    (hg : ActsThrough act (embeddingGlobalSection S σ) g) (f : T ⟶ S)
    [f.IsOver (Spec (.of (𝓞 K)))] :
    ActsThrough (pullbackAction act f) (embeddingGlobalSection T σ)
      ((Scheme.Modules.pullback f).map g) := by
  have h : f.appTop.hom.comp (embeddingGlobalSection S σ) = embeddingGlobalSection T σ :=
    RingHom.ext (f.appTop_embeddingGlobalSection σ)
  exact h ▸ hg.pullback f

end Action

section Eigensheaf

variable [NumberField L] [CharZero K] {M N P : S.Modules}
variable (hK : Fintype.card (L →+* K) = Module.finrank ℚ L)
variable (hd : IsUnit ((discr L : ℤ) : Γ(S, ⊤)))
variable (act : 𝓞 L →+* End M) (actN : 𝓞 L →+* End N) (actP : 𝓞 L →+* End P) (σ : L →+* K)

/-- The idempotent endomorphism of `M` at an embedding `σ`: the action on `M` of the idempotent of
`Γ(S, ⊤) ⊗ 𝓞 L` at `σ`. -/
def embeddingEigenIdempotent : End M :=
  letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  tensorToEnd act (embeddingIdempotent hK hd σ)

/-- The idempotents at the embeddings of `L` form a complete orthogonal family in `End M`. -/
theorem completeOrthogonalIdempotents_embeddingEigenIdempotent :
    CompleteOrthogonalIdempotents (embeddingEigenIdempotent hK hd act) :=
  letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  (completeOrthogonalIdempotents_embeddingIdempotent hK hd).map (tensorToEnd act)

/-- The idempotents at the embeddings of `L` sum to the identity of `M`. -/
@[simp]
theorem sum_embeddingEigenIdempotent_asHom :
    ∑ τ, (embeddingEigenIdempotent hK hd act τ).asHom = 𝟙 M := by
  rw [← End.sum_asHom, (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).complete,
    End.one_asHom]

/-- `𝓞 L` acts through `σ` on the image of the idempotent at `σ`. -/
theorem actsThrough_embeddingEigenIdempotent :
    ActsThrough act (embeddingGlobalSection S σ) (embeddingEigenIdempotent hK hd act σ).asHom := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  refine actsThrough_iff.2 fun ℓ ↦ ?_
  have h := congrArg (fun t ↦ (tensorToEnd act t).asHom)
    (one_tmul_mul_embeddingIdempotent hK hd σ ℓ)
  simp only [map_mul, End.mul_asHom, tensorToEnd_tmul_asHom, globalSectionsSmul_one,
    Category.comp_id, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, map_one, End.one_asHom, Category.id_comp] at h
  rw [embeddingEigenIdempotent, h, embeddingRingHom_eq_embeddingGlobalSection,
    globalSectionsSmul_naturality]

variable {act actN actP σ}

/-- A morphism on which `𝓞 L` acts through `σ` is fixed by the idempotent at `σ`. -/
theorem ActsThrough.comp_embeddingEigenIdempotent {f : N ⟶ M}
    (hf : ActsThrough act (embeddingGlobalSection S σ) f) :
    f ≫ (embeddingEigenIdempotent hK hd act σ).asHom = f := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  rw [embeddingEigenIdempotent, hf.comp_tensorToEnd_embeddingEval,
    embeddingEval_embeddingIdempotent_self,
    globalSectionsSmul_one, Category.id_comp]

/-- A morphism on which `𝓞 L` acts through `σ` is killed by the idempotent at any other
embedding. -/
theorem ActsThrough.comp_embeddingEigenIdempotent_of_ne {f : N ⟶ M}
    (hf : ActsThrough act (embeddingGlobalSection S σ) f)
    {τ : L →+* K} (h : σ ≠ τ) : f ≫ (embeddingEigenIdempotent hK hd act τ).asHom = 0 := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  rw [embeddingEigenIdempotent, hf.comp_tensorToEnd_embeddingEval,
    embeddingEval_embeddingIdempotent_of_ne hK hd h, globalSectionsSmul_zero, zero_comp]

/-- `𝓞 L` acts through `σ` on a morphism to `M` if and only if the idempotent at `σ` fixes it. -/
theorem actsThrough_iff_comp_embeddingEigenIdempotent {f : N ⟶ M} :
    ActsThrough act (embeddingGlobalSection S σ) f ↔
      f ≫ (embeddingEigenIdempotent hK hd act σ).asHom = f :=
  ⟨fun hf ↦ hf.comp_embeddingEigenIdempotent hK hd,
    fun h ↦ h ▸ (actsThrough_embeddingEigenIdempotent hK hd act σ).comp f⟩

/-- The idempotent at `σ` picks out the summand `g σ` of a sum of morphisms `g τ` such that
`𝓞 L` acts through `τ` on `g τ`. -/
theorem sum_comp_embeddingEigenIdempotent {g : (L →+* K) → (N ⟶ M)}
    (h : ∀ τ, ActsThrough act (embeddingGlobalSection S τ) (g τ)) (σ : L →+* K) :
    (∑ τ, g τ) ≫ (embeddingEigenIdempotent hK hd act σ).asHom = g σ := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single σ
    (fun τ _ hτ ↦ (h τ).comp_embeddingEigenIdempotent_of_ne hK hd hτ) (by simp),
    (h σ).comp_embeddingEigenIdempotent hK hd]

/-- **Uniqueness of the splitting**: a family of endomorphisms `e τ` of `M` with sum the identity,
such that `𝓞 L` acts through `τ` on the image of `e τ`, is the family of idempotents at the
embeddings. -/
theorem eq_embeddingEigenIdempotent_of_sum_eq_id {e : (L →+* K) → (M ⟶ M)} (he : ∑ τ, e τ = 𝟙 M)
    (h : ∀ τ, ActsThrough act (embeddingGlobalSection S τ) (e τ)) (σ : L →+* K) :
    e σ = (embeddingEigenIdempotent hK hd act σ).asHom := by
  rw [← sum_comp_embeddingEigenIdempotent hK hd h σ, he, Category.id_comp]

variable (act σ)

/-- The **embedding eigensheaf** `M(σ)` of an `𝒪_S`-module `M` with an action of `𝓞 L`: the largest
submodule of `M` on which `𝓞 L` acts through `σ`. -/
def embeddingEigensheaf : S.Modules :=
  ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ).image

/-- The inclusion `M(σ) ⟶ M`. -/
def embeddingEigensheafι : embeddingEigensheaf hK hd act σ ⟶ M :=
  ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ).imageι

/-- The projection `M ⟶ M(σ)`. -/
def embeddingEigensheafπ : M ⟶ embeddingEigensheaf hK hd act σ :=
  ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ).imageπ

@[reassoc (attr := simp)]
theorem embeddingEigensheafι_comp_embeddingEigensheafπ :
    embeddingEigensheafι hK hd act σ ≫ embeddingEigensheafπ hK hd act σ = 𝟙 _ :=
  IsIdempotentElem.imageι_comp_imageπ _

/-- Distinct embedding eigensheaves are orthogonal. -/
@[reassoc (attr := simp)]
theorem embeddingEigensheafι_comp_embeddingEigensheafπ_of_ne {σ τ : L →+* K} (h : σ ≠ τ) :
    embeddingEigensheafι hK hd act σ ≫ embeddingEigensheafπ hK hd act τ = 0 :=
  (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).imageι_comp_imageπ_of_ne h

@[reassoc (attr := simp)]
theorem embeddingEigensheafπ_comp_embeddingEigensheafι :
    embeddingEigensheafπ hK hd act σ ≫ embeddingEigensheafι hK hd act σ =
      (embeddingEigenIdempotent hK hd act σ).asHom :=
  IsIdempotentElem.imageπ_comp_imageι _

@[reassoc (attr := simp)]
theorem embeddingEigensheafι_comp_embeddingEigenIdempotent :
    embeddingEigensheafι hK hd act σ ≫ (embeddingEigenIdempotent hK hd act σ).asHom =
      embeddingEigensheafι hK hd act σ :=
  IsIdempotentElem.imageι_comp_asHom _

@[reassoc (attr := simp)]
theorem embeddingEigenIdempotent_comp_embeddingEigensheafπ :
    (embeddingEigenIdempotent hK hd act σ).asHom ≫ embeddingEigensheafπ hK hd act σ =
      embeddingEigensheafπ hK hd act σ :=
  IsIdempotentElem.asHom_comp_imageπ _

/-- The projections to the embedding eigensheaves, followed by the inclusions, sum to the identity
of `M`. -/
theorem sum_embeddingEigensheafπ_comp_embeddingEigensheafι :
    ∑ τ, embeddingEigensheafπ hK hd act τ ≫ embeddingEigensheafι hK hd act τ = 𝟙 M := by
  simp

/-- `M(σ)` is a retract, that is, a direct summand, of `M`. -/
def embeddingEigensheafRetract : Retract (embeddingEigensheaf hK hd act σ) M :=
  IsIdempotentElem.imageRetract _

@[simp]
theorem embeddingEigensheafRetract_i :
    (embeddingEigensheafRetract hK hd act σ).i = embeddingEigensheafι hK hd act σ :=
  IsIdempotentElem.imageRetract_i _

@[simp]
theorem embeddingEigensheafRetract_r :
    (embeddingEigensheafRetract hK hd act σ).r = embeddingEigensheafπ hK hd act σ :=
  IsIdempotentElem.imageRetract_r _

instance : IsSplitMono (embeddingEigensheafι hK hd act σ) :=
  inferInstanceAs (IsSplitMono (IsIdempotentElem.imageι _))

instance : IsSplitEpi (embeddingEigensheafπ hK hd act σ) :=
  inferInstanceAs (IsSplitEpi (IsIdempotentElem.imageπ _))

/-- `𝓞 L` acts on `M(σ)` through `σ`. -/
theorem actsThrough_embeddingEigensheafι :
    ActsThrough act (embeddingGlobalSection S σ) (embeddingEigensheafι hK hd act σ) :=
  (actsThrough_iff_comp_embeddingEigenIdempotent hK hd).2
    (embeddingEigensheafι_comp_embeddingEigenIdempotent ..)

variable {act σ}

/-- `M(σ)` is the **largest submodule of `M` on which `𝓞 L` acts through `σ`**: a morphism to `M`
factors through `M(σ)` if and only if `𝓞 L` acts on it through `σ`. The factorization is unique
because `M(σ) ⟶ M` is a monomorphism. -/
theorem exists_comp_embeddingEigensheafι_iff {f : N ⟶ M} :
    (∃ g, g ≫ embeddingEigensheafι hK hd act σ = f) ↔
      ActsThrough act (embeddingGlobalSection S σ) f :=
  (IsIdempotentElem.exists_comp_imageι_iff _ f).trans
    (actsThrough_iff_comp_embeddingEigenIdempotent hK hd).symm

/-- The factorization through `M(σ)` of a morphism to `M` on which `𝓞 L` acts through `σ`. -/
def embeddingEigensheafLift (f : N ⟶ M) (_ : ActsThrough act (embeddingGlobalSection S σ) f) :
    N ⟶ embeddingEigensheaf hK hd act σ :=
  f ≫ embeddingEigensheafπ hK hd act σ

@[reassoc (attr := simp)]
theorem embeddingEigensheafLift_comp_embeddingEigensheafι (f : N ⟶ M)
    (hf : ActsThrough act (embeddingGlobalSection S σ) f) :
    embeddingEigensheafLift hK hd f hf ≫ embeddingEigensheafι hK hd act σ = f := by
  rw [embeddingEigensheafLift, Category.assoc, embeddingEigensheafπ_comp_embeddingEigensheafι,
    hf.comp_embeddingEigenIdempotent]

variable (act)

/-- The inclusions and projections of the embedding eigensheaves, as a bicone with point `M`: the
bicone `CompleteOrthogonalIdempotents.imageBicone` of the idempotents at the embeddings. -/
-- Exposed because the types of the inclusions and projections of the bicone mention its point,
-- which has to reduce to `M`.
@[expose, simps]
def embeddingEigensheafBicone : Bicone (embeddingEigensheaf hK hd act) where
  pt := M
  ι := embeddingEigensheafι hK hd act
  π := embeddingEigensheafπ hK hd act
  ι_π := by
    exact (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).imageBicone.ι_π

/-- **The embedding eigensheaf decomposition** `M = ⨁_σ M(σ)`. -/
def embeddingEigensheafBiconeIsBilimit : (embeddingEigensheafBicone hK hd act).IsBilimit :=
  (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).imageBiconeIsBilimit

variable (σ)

/-- The embedding eigensheaves of a quasi-coherent sheaf are quasi-coherent. -/
instance [M.IsQuasicoherent] : (embeddingEigensheaf hK hd act σ).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_retract
    (embeddingEigensheafRetract hK hd act σ) ‹_›

/-- The embedding eigensheaves of a finite locally free sheaf are finite locally free. -/
theorem isFiniteLocallyFree_embeddingEigensheaf (hM : isFiniteLocallyFree S M) :
    isFiniteLocallyFree S (embeddingEigensheaf hK hd act σ) :=
  (isFiniteLocallyFree S).prop_of_retract (embeddingEigensheafRetract hK hd act σ) hM

/-- The sections of `M(σ)` over an open `U` are the sections of `M` over `U` on which `𝓞 L` acts
through `σ`. -/
theorem mem_range_embeddingEigensheafι_app_iff (U : S.Opens) (m : Γ(M, U)) :
    m ∈ Set.range ((embeddingEigensheafι hK hd act σ).app U) ↔
      ∀ ℓ : 𝓞 L, (act ℓ).asHom.app U m =
        S.presheaf.map U.leTop.op (embeddingGlobalSection S σ ℓ) • m := by
  constructor
  · rintro ⟨s, rfl⟩ ℓ
    have h := congrArg (fun g ↦ g.app U s)
      (actsThrough_iff.1 (actsThrough_embeddingEigensheafι hK hd act σ) ℓ)
    simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h
    rw [h, ← Hom.app_smul, globalSectionsSmul_app]
    exact congrArg ((embeddingEigensheafι hK hd act σ).app U) (Scheme.Modules.smul_apply _ _)
  · intro h
    refine ⟨(embeddingEigensheafπ hK hd act σ).app U m, ?_⟩
    let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app,
      embeddingEigensheafπ_comp_embeddingEigensheafι, embeddingEigenIdempotent,
      tensorToEnd_app_apply_of_forall_app_eq_smul h (embeddingEval_tmul_eq_mul σ),
      RingHom.coe_coe, embeddingEval_embeddingIdempotent_self, map_one, one_smul]

/-- If all the embedding eigensheaves of `M` are finite locally free, then so is `M`, their direct
sum. -/
theorem isFiniteLocallyFree_of_forall_embeddingEigensheaf
    (h : ∀ σ, isFiniteLocallyFree S (embeddingEigensheaf hK hd act σ)) :
    isFiniteLocallyFree S M :=
  (isFiniteLocallyFree S).prop_of_isLimit_fan
    (embeddingEigensheafBiconeIsBilimit hK hd act).isLimit h

/-- `M` is finite locally free if and only if all its embedding eigensheaves are. -/
theorem isFiniteLocallyFree_iff_forall_embeddingEigensheaf :
    isFiniteLocallyFree S M ↔ ∀ σ, isFiniteLocallyFree S (embeddingEigensheaf hK hd act σ) :=
  ⟨fun h σ ↦ isFiniteLocallyFree_embeddingEigensheaf hK hd act σ h,
    isFiniteLocallyFree_of_forall_embeddingEigensheaf hK hd act⟩

section Functoriality

variable {act}

/-- The morphism `M(σ) ⟶ N(σ)` induced by an `𝓞 L`-equivariant morphism `M ⟶ N`. -/
def embeddingEigensheafMap (φ : M ⟶ N) (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    embeddingEigensheaf hK hd act σ ⟶ embeddingEigensheaf hK hd actN σ :=
  embeddingEigensheafLift hK hd (embeddingEigensheafι hK hd act σ ≫ φ)
    ((actsThrough_embeddingEigensheafι hK hd act σ).comp_of_comm hφ)

@[reassoc (attr := simp)]
theorem embeddingEigensheafMap_comp_embeddingEigensheafι (φ : M ⟶ N)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    embeddingEigensheafMap hK hd σ φ hφ ≫ embeddingEigensheafι hK hd actN σ =
      embeddingEigensheafι hK hd act σ ≫ φ :=
  embeddingEigensheafLift_comp_embeddingEigensheafι ..

/-- The idempotents at an embedding commute with equivariant morphisms. -/
@[reassoc]
theorem embeddingEigenIdempotent_comp_of_comm (φ : M ⟶ N)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    (embeddingEigenIdempotent hK hd act σ).asHom ≫ φ =
      φ ≫ (embeddingEigenIdempotent hK hd actN σ).asHom := by
  have h (τ : L →+* K) : ActsThrough actN (embeddingGlobalSection S τ)
      ((embeddingEigenIdempotent hK hd act τ).asHom ≫ φ) :=
    (actsThrough_embeddingEigenIdempotent hK hd act τ).comp_of_comm hφ
  rw [← sum_comp_embeddingEigenIdempotent hK hd h σ, ← Preadditive.sum_comp,
    sum_embeddingEigenIdempotent_asHom, Category.id_comp]

@[reassoc (attr := simp)]
theorem embeddingEigensheafπ_comp_embeddingEigensheafMap (φ : M ⟶ N)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    embeddingEigensheafπ hK hd act σ ≫ embeddingEigensheafMap hK hd σ φ hφ =
      φ ≫ embeddingEigensheafπ hK hd actN σ := by
  rw [← cancel_mono (embeddingEigensheafι hK hd actN σ)]
  simp [embeddingEigenIdempotent_comp_of_comm hK hd σ φ hφ]

@[simp]
theorem embeddingEigensheafMap_id :
    embeddingEigensheafMap hK hd σ (𝟙 M) (fun ℓ ↦ by simp : ∀ ℓ, (act ℓ).asHom ≫ 𝟙 M = _) =
      𝟙 (embeddingEigensheaf hK hd act σ) := by
  rw [← cancel_mono (embeddingEigensheafι hK hd act σ)]
  simp

/-- The induced morphisms of eigensheaves compose. The composite is on the left, since the action on
the middle module cannot be read off from the right side. -/
@[reassoc (attr := simp)]
theorem embeddingEigensheafMap_comp_embeddingEigensheafMap (φ : M ⟶ N) (ψ : N ⟶ P)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom)
    (hψ : ∀ ℓ, (actN ℓ).asHom ≫ ψ = ψ ≫ (actP ℓ).asHom) :
    embeddingEigensheafMap hK hd σ φ hφ ≫ embeddingEigensheafMap hK hd σ ψ hψ =
      embeddingEigensheafMap hK hd σ (φ ≫ ψ)
        (fun ℓ ↦ by rw [reassoc_of% (hφ ℓ), hψ, Category.assoc]) := by
  rw [← cancel_mono (embeddingEigensheafι hK hd actP σ)]
  simp

/-- The isomorphism `M(σ) ≅ N(σ)` induced by an `𝓞 L`-equivariant isomorphism `M ≅ N`. -/
def embeddingEigensheafIso (e : M ≅ N) (he : ∀ ℓ, (act ℓ).asHom ≫ e.hom = e.hom ≫ (actN ℓ).asHom) :
    embeddingEigensheaf hK hd act σ ≅ embeddingEigensheaf hK hd actN σ where
  hom := embeddingEigensheafMap hK hd σ e.hom he
  inv := embeddingEigensheafMap hK hd σ e.inv fun ℓ ↦ by
    rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem embeddingEigensheafIso_hom (e : M ≅ N)
    (he : ∀ ℓ, (act ℓ).asHom ≫ e.hom = e.hom ≫ (actN ℓ).asHom) :
    (embeddingEigensheafIso hK hd σ e he).hom = embeddingEigensheafMap hK hd σ e.hom he :=
  (rfl)

@[simp]
theorem embeddingEigensheafIso_inv (e : M ≅ N)
    (he : ∀ ℓ, (act ℓ).asHom ≫ e.hom = e.hom ≫ (actN ℓ).asHom) :
    (embeddingEigensheafIso hK hd σ e he).inv = embeddingEigensheafMap hK hd σ e.inv
      (fun ℓ ↦ by rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]) :=
  (rfl)

end Functoriality

/-- The projection `M ⟶ M(σ)` carries the action of `ℓ : 𝓞 L` to multiplication by `σ(ℓ)`. -/
@[reassoc]
theorem act_comp_embeddingEigensheafπ (ℓ : 𝓞 L) :
    (act ℓ).asHom ≫ embeddingEigensheafπ hK hd act σ =
      embeddingEigensheafπ hK hd act σ ≫
        (embeddingEigensheaf hK hd act σ).globalSectionsSmul (embeddingGlobalSection S σ ℓ) := by
  have hcomm (ℓ' : 𝓞 L) : (act ℓ').asHom ≫ (act ℓ).asHom = (act ℓ).asHom ≫ (act ℓ').asHom := by
    rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]
  rw [← cancel_mono (embeddingEigensheafι hK hd act σ), Category.assoc, Category.assoc,
    embeddingEigensheafπ_comp_embeddingEigensheafι,
    ← actsThrough_iff.1 (actsThrough_embeddingEigensheafι hK hd act σ) ℓ,
    embeddingEigensheafπ_comp_embeddingEigensheafι_assoc,
    embeddingEigenIdempotent_comp_of_comm hK hd σ _ hcomm]

section BaseChange

variable {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))]

/-- The idempotents at the embeddings commute with base change. -/
@[simp]
theorem pullback_map_embeddingEigenIdempotent :
    (pullback f).map (embeddingEigenIdempotent hK hd act σ).asHom =
      (embeddingEigenIdempotent hK (f.isUnit_intCast hd) (pullbackAction act f) σ).asHom := by
  refine eq_embeddingEigenIdempotent_of_sum_eq_id hK _
    (e := fun τ ↦ (pullback f).map (embeddingEigenIdempotent hK hd act τ).asHom) ?_
    (fun τ ↦
      (actsThrough_embeddingEigenIdempotent hK hd act τ).pullback_embeddingGlobalSection f) σ
  rw [← Functor.map_sum, sum_embeddingEigenIdempotent_asHom, CategoryTheory.Functor.map_id]

/-- **Base change of the embedding eigensheaves**: `f^* (M(σ)) ≅ (f^* M)(σ)`. -/
def pullbackEmbeddingEigensheafIso :
    (pullback f).obj (embeddingEigensheaf hK hd act σ) ≅
      embeddingEigensheaf hK (f.isUnit_intCast hd) (pullbackAction act f) σ where
  hom := (pullback f).map (embeddingEigensheafι hK hd act σ) ≫ embeddingEigensheafπ hK _ _ σ
  inv := embeddingEigensheafι hK _ _ σ ≫ (pullback f).map (embeddingEigensheafπ hK hd act σ)
  hom_inv_id := by
    rw [Category.assoc, embeddingEigensheafπ_comp_embeddingEigensheafι_assoc,
      ← pullback_map_embeddingEigenIdempotent hK hd act σ f, ← Functor.map_comp,
      ← Functor.map_comp, embeddingEigenIdempotent_comp_embeddingEigensheafπ,
      embeddingEigensheafι_comp_embeddingEigensheafπ, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [Category.assoc, ← Functor.map_comp_assoc,
      embeddingEigensheafπ_comp_embeddingEigensheafι hK hd act σ,
      pullback_map_embeddingEigenIdempotent, embeddingEigenIdempotent_comp_embeddingEigensheafπ,
      embeddingEigensheafι_comp_embeddingEigensheafπ]

/-- The base change isomorphism is compatible with the inclusions into `f^* M`. -/
@[reassoc (attr := simp)]
theorem pullbackEmbeddingEigensheafIso_hom_comp_embeddingEigensheafι :
    (pullbackEmbeddingEigensheafIso hK hd act σ f).hom ≫ embeddingEigensheafι hK _ _ σ =
      (pullback f).map (embeddingEigensheafι hK hd act σ) := by
  have h := (actsThrough_embeddingEigensheafι hK hd act σ).pullback_embeddingGlobalSection f
  dsimp only [pullbackEmbeddingEigensheafIso]
  rw [Category.assoc, embeddingEigensheafπ_comp_embeddingEigensheafι,
    h.comp_embeddingEigenIdempotent]

/-- The inverse of the base change isomorphism is compatible with the inclusions into `f^* M`. -/
@[reassoc (attr := simp)]
theorem pullbackEmbeddingEigensheafIso_inv_comp_pullback_map_embeddingEigensheafι :
    (pullbackEmbeddingEigensheafIso hK hd act σ f).inv ≫
        (pullback f).map (embeddingEigensheafι hK hd act σ) =
      embeddingEigensheafι hK (f.isUnit_intCast hd) (pullbackAction act f) σ := by
  rw [Iso.inv_comp_eq, pullbackEmbeddingEigensheafIso_hom_comp_embeddingEigensheafι]

/-- The base change isomorphism is compatible with the projections from `f^* M`. -/
@[reassoc (attr := simp)]
theorem pullback_map_embeddingEigensheafπ_comp_pullbackEmbeddingEigensheafIso_hom :
    (pullback f).map (embeddingEigensheafπ hK hd act σ) ≫
        (pullbackEmbeddingEigensheafIso hK hd act σ f).hom =
      embeddingEigensheafπ hK (f.isUnit_intCast hd) (pullbackAction act f) σ := by
  dsimp only [pullbackEmbeddingEigensheafIso]
  rw [← Functor.map_comp_assoc, embeddingEigensheafπ_comp_embeddingEigensheafι,
    pullback_map_embeddingEigenIdempotent, embeddingEigenIdempotent_comp_embeddingEigensheafπ]

/-- The inverse of the base change isomorphism is compatible with the projections from
`f^* M`. -/
@[reassoc (attr := simp)]
theorem embeddingEigensheafπ_comp_pullbackEmbeddingEigensheafIso_inv :
    embeddingEigensheafπ hK (f.isUnit_intCast hd) (pullbackAction act f) σ ≫
        (pullbackEmbeddingEigensheafIso hK hd act σ f).inv =
      (pullback f).map (embeddingEigensheafπ hK hd act σ) := by
  rw [Iso.comp_inv_eq, pullback_map_embeddingEigensheafπ_comp_pullbackEmbeddingEigensheafIso_hom]

/-- The base change isomorphism is natural in `𝓞 L`-equivariant morphisms. -/
@[reassoc]
theorem pullbackEmbeddingEigensheafIso_hom_naturality (φ : M ⟶ N)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    (pullback f).map (embeddingEigensheafMap hK hd σ φ hφ) ≫
        (pullbackEmbeddingEigensheafIso hK hd actN σ f).hom =
      (pullbackEmbeddingEigensheafIso hK hd act σ f).hom ≫
        embeddingEigensheafMap hK (f.isUnit_intCast hd) σ ((pullback f).map φ)
          (fun ℓ ↦ by rw [pullbackAction_asHom, pullbackAction_asHom, ← Functor.map_comp, hφ,
            Functor.map_comp]) := by
  rw [← cancel_mono (embeddingEigensheafι hK _ (pullbackAction actN f) σ), Category.assoc,
    pullbackEmbeddingEigensheafIso_hom_comp_embeddingEigensheafι, ← Functor.map_comp,
    embeddingEigensheafMap_comp_embeddingEigensheafι, Category.assoc,
    embeddingEigensheafMap_comp_embeddingEigensheafι,
    pullbackEmbeddingEigensheafIso_hom_comp_embeddingEigensheafι_assoc, Functor.map_comp]

end BaseChange

end Eigensheaf

end AlgebraicGeometry.Scheme.Modules
