/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Retract
public import TauCeti.CategoryTheory.Idempotents.OrthogonalFamily
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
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

* `AlgebraicGeometry.Scheme.Modules.ActsThrough act σ f`: the action of `𝓞 L` on the image of
  `f : N ⟶ M` is through `σ`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigenIdempotent`: the idempotent of `End M` at `σ`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheaf`: the direct summand `M(σ)`, with
  inclusion `embeddingEigensheafι` and projection `embeddingEigensheafπ`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheafMap`: functoriality in equivariant
  morphisms.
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
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_embeddingEigensheaf`: the summands of a
  finite locally free sheaf are finite locally free.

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
def embeddingGlobalSection (σ : L →+* K) : 𝓞 L →+* Γ(S, ⊤) :=
  letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  embeddingRingHom L K Γ(S, ⊤) σ

/-- `TauCeti.NumberField.embeddingRingHom` on the global sections of a scheme over `𝓞 K` is the
global function `σ(ℓ)`. -/
@[simp]
theorem embeddingRingHom_eq_embeddingGlobalSection (σ : L →+* K) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    embeddingRingHom L K Γ(S, ⊤) σ = embeddingGlobalSection S σ :=
  (rfl)

@[simp]
theorem embeddingGlobalSection_apply (σ : L →+* K) (ℓ : 𝓞 L) :
    embeddingGlobalSection S σ ℓ =
      baseRingToGlobalSections (𝓞 K) S (RingOfIntegers.mapRingHom σ ℓ) := by
  rw [embeddingGlobalSection, embeddingRingHom_apply, RingHom.algebraMap_toAlgebra]

/-- Pulling back the global function `σ(ℓ)` along a morphism over `𝓞 K` gives `σ(ℓ)`. -/
theorem appTop_embeddingGlobalSection {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S)
    [f.IsOver (Spec (.of (𝓞 K)))] (σ : L →+* K) (ℓ : 𝓞 L) :
    f.appTop (embeddingGlobalSection S σ ℓ) = embeddingGlobalSection T σ ℓ := by
  rw [embeddingGlobalSection_apply, embeddingGlobalSection_apply,
    f.appTop_baseRingToGlobalSections]

variable {M N : S.Modules} (act : 𝓞 L →+* End M)

/-- A morphism `f : N ⟶ M` has image on which `𝓞 L` acts through `σ`: composing `f` with the
action of `ℓ` is multiplication by the global function `σ(ℓ)`. -/
def ActsThrough (σ : L →+* K) (f : N ⟶ M) : Prop :=
  ∀ ℓ : 𝓞 L, f ≫ (act ℓ).asHom = N.globalSectionsSmul (embeddingGlobalSection S σ ℓ) ≫ f

variable {act} in
theorem actsThrough_iff {σ : L →+* K} {f : N ⟶ M} :
    ActsThrough act σ f ↔ ∀ ℓ : 𝓞 L,
      f ≫ (act ℓ).asHom = N.globalSectionsSmul (embeddingGlobalSection S σ ℓ) ≫ f :=
  Iff.rfl

variable {act} in
/-- Precomposition preserves the condition that `𝓞 L` acts through `σ`. -/
theorem ActsThrough.comp {σ : L →+* K} {f : N ⟶ M} (hf : ActsThrough act σ f) {P : S.Modules}
    (g : P ⟶ N) : ActsThrough act σ (g ≫ f) := fun ℓ ↦ by
  rw [Category.assoc, hf ℓ, ← globalSectionsSmul_naturality_assoc]

variable {act} in
/-- An equivariant morphism carries morphisms on which `𝓞 L` acts through `σ` to such morphisms. -/
theorem ActsThrough.comp_of_comm {σ : L →+* K} {P : S.Modules} {f : P ⟶ M}
    (hf : ActsThrough act σ f) {φ : M ⟶ N} {actN : 𝓞 L →+* End N}
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) : ActsThrough actN σ (f ≫ φ) := fun ℓ ↦ by
  rw [Category.assoc, ← hφ, reassoc_of% (hf ℓ)]

/-- The action of `Γ(S, ⊤) ⊗ 𝓞 L` on an `𝒪_S`-module carrying an action of `𝓞 L`. -/
def tensorToEnd : Γ(S, ⊤) ⊗[ℤ] 𝓞 L →+* End M :=
  letI : Algebra ℤ (End M) := Ring.toIntAlgebra _
  (Algebra.TensorProduct.lift (globalSectionsAction M).toIntAlgHom act.toIntAlgHom
    fun r ℓ ↦ End.ext <| by
      simpa using (globalSectionsSmul_naturality (act ℓ).asHom r).symm).toRingHom

@[simp]
theorem tensorToEnd_tmul_asHom (r : Γ(S, ⊤)) (ℓ : 𝓞 L) :
    (tensorToEnd act (r ⊗ₜ ℓ)).asHom = (act ℓ).asHom ≫ M.globalSectionsSmul r := by
  let : Algebra ℤ (End M) := Ring.toIntAlgebra _
  refine (congrArg End.asHom (Algebra.TensorProduct.lift_tmul _ _ _ r ℓ)).trans ?_
  simp

/-- If `𝓞 L` acts through `σ` on `f : N ⟶ M`, then `t : Γ(S, ⊤) ⊗ 𝓞 L` acts on `f` as the scalar
`σ(t)`. -/
theorem ActsThrough.comp_tensorToEnd {σ : L →+* K} {f : N ⟶ M} (hf : ActsThrough act σ f)
    (t : Γ(S, ⊤) ⊗[ℤ] 𝓞 L) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    f ≫ (tensorToEnd act t).asHom =
      N.globalSectionsSmul (embeddingEval L K Γ(S, ⊤) σ t) ≫ f := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  induction t using TensorProduct.inductionOn with
  | tmul r ℓ =>
    rw [tensorToEnd_tmul_asHom, embeddingEval_tmul, globalSectionsSmul_mul, Category.assoc,
      reassoc_of% (hf ℓ)]
    rw [← globalSectionsSmul_naturality, embeddingRingHom_eq_embeddingGlobalSection]
  | add s t hs ht =>
    rw [map_add, map_add, End.add_asHom, Preadditive.comp_add, hs, ht, globalSectionsSmul_add,
      Preadditive.add_comp]

/-- On a section `m` on which `𝓞 L` acts through `σ`, the action of `t : Γ(S, ⊤) ⊗ 𝓞 L` is
multiplication by the scalar `σ(t)`. -/
theorem tensorToEnd_app_apply {σ : L →+* K} {U : S.Opens} {m : Γ(M, U)}
    (hm : ∀ ℓ : 𝓞 L, (act ℓ).asHom.app U m =
      S.presheaf.map U.leTop.op (embeddingGlobalSection S σ ℓ) • m) (t : Γ(S, ⊤) ⊗[ℤ] 𝓞 L) :
    letI := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    (tensorToEnd act t).asHom.app U m =
      S.presheaf.map U.leTop.op (embeddingEval L K Γ(S, ⊤) σ t) • m := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  induction t using TensorProduct.inductionOn with
  | tmul r ℓ =>
    rw [tensorToEnd_tmul_asHom, embeddingEval_tmul, embeddingRingHom_eq_embeddingGlobalSection,
      Hom.comp_app, ConcreteCategory.comp_apply, hm, globalSectionsSmul_app, map_mul, mul_smul]
    exact M.smul_apply _ _
  | add s t hs ht =>
    rw [map_add, map_add, map_add, End.add_asHom, add_smul, ← hs, ← ht, Hom.add_app,
      AddCommGrpCat.hom_add_apply]

section Pullback

variable {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))]

/-- The action of `𝓞 L` on the pullback of `M`. -/
def pullbackAction : 𝓞 L →+* End ((pullback f).obj M) :=
  ((pullback f).mapEndRingHom M).comp act

@[simp]
theorem pullbackAction_asHom (ℓ : 𝓞 L) :
    (pullbackAction act f ℓ).asHom = (pullback f).map (act ℓ).asHom := by
  simp [pullbackAction]

variable {act} in
/-- If `𝓞 L` acts through `σ` on a morphism, it acts through `σ` on its pullback. -/
theorem ActsThrough.pullback {σ : L →+* K} {g : N ⟶ M} (hg : ActsThrough act σ g) :
    ActsThrough (pullbackAction act f) σ ((pullback f).map g) := fun ℓ ↦ by
  rw [pullbackAction_asHom, ← Functor.map_comp, hg ℓ, Functor.map_comp,
    pullback_map_globalSectionsSmul, appTop_embeddingGlobalSection]

end Pullback

end Action

omit [S.Over (Spec (.of (𝓞 K)))] in
/-- The discriminant of `L` stays a global unit on every scheme over `S`. -/
theorem isUnit_discr_of_hom [NumberField L] {T : Scheme.{u}} (f : T ⟶ S)
    (hd : IsUnit ((discr L : ℤ) : Γ(S, ⊤))) : IsUnit ((discr L : ℤ) : Γ(T, ⊤)) := by
  simpa using hd.map (Scheme.Hom.appTop f).hom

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
    ActsThrough act σ (embeddingEigenIdempotent hK hd act σ).asHom := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  intro ℓ
  have h := congrArg (fun t ↦ (tensorToEnd act t).asHom)
    (one_tmul_mul_embeddingIdempotent hK hd σ ℓ)
  simp only [map_mul, End.mul_asHom, tensorToEnd_tmul_asHom, globalSectionsSmul_one,
    Category.comp_id, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, map_one, End.one_asHom, Category.id_comp] at h
  rw [embeddingEigenIdempotent, h, embeddingRingHom_eq_embeddingGlobalSection,
    globalSectionsSmul_naturality]

variable {act actN actP σ}

/-- A morphism on which `𝓞 L` acts through `σ` is fixed by the idempotent at `σ`. -/
theorem ActsThrough.comp_embeddingEigenIdempotent {f : N ⟶ M} (hf : ActsThrough act σ f) :
    f ≫ (embeddingEigenIdempotent hK hd act σ).asHom = f := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  rw [embeddingEigenIdempotent, hf.comp_tensorToEnd, embeddingEval_embeddingIdempotent_self,
    globalSectionsSmul_one, Category.id_comp]

/-- A morphism on which `𝓞 L` acts through `σ` is killed by the idempotent at any other
embedding. -/
theorem ActsThrough.comp_embeddingEigenIdempotent_of_ne {f : N ⟶ M} (hf : ActsThrough act σ f)
    {τ : L →+* K} (h : σ ≠ τ) : f ≫ (embeddingEigenIdempotent hK hd act τ).asHom = 0 := by
  let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
  rw [embeddingEigenIdempotent, hf.comp_tensorToEnd,
    embeddingEval_embeddingIdempotent_of_ne hK hd h, globalSectionsSmul_zero, zero_comp]

/-- `𝓞 L` acts through `σ` on a morphism to `M` if and only if the idempotent at `σ` fixes it. -/
theorem actsThrough_iff_comp_embeddingEigenIdempotent {f : N ⟶ M} :
    ActsThrough act σ f ↔ f ≫ (embeddingEigenIdempotent hK hd act σ).asHom = f :=
  ⟨fun hf ↦ hf.comp_embeddingEigenIdempotent hK hd,
    fun h ↦ h ▸ (actsThrough_embeddingEigenIdempotent hK hd act σ).comp f⟩

/-- The idempotent at `σ` picks out the summand `g σ` of a sum of morphisms `g τ` such that
`𝓞 L` acts through `τ` on `g τ`. -/
theorem sum_comp_embeddingEigenIdempotent {g : (L →+* K) → (N ⟶ M)}
    (h : ∀ τ, ActsThrough act τ (g τ)) (σ : L →+* K) :
    (∑ τ, g τ) ≫ (embeddingEigenIdempotent hK hd act σ).asHom = g σ := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single σ
    (fun τ _ hτ ↦ (h τ).comp_embeddingEigenIdempotent_of_ne hK hd hτ) (by simp),
    (h σ).comp_embeddingEigenIdempotent hK hd]

/-- **Uniqueness of the splitting**: a family of endomorphisms `e τ` of `M` with sum the identity,
such that `𝓞 L` acts through `τ` on the image of `e τ`, is the family of idempotents at the
embeddings. -/
theorem eq_embeddingEigenIdempotent_of_sum_eq_id {e : (L →+* K) → (M ⟶ M)} (he : ∑ τ, e τ = 𝟙 M)
    (h : ∀ τ, ActsThrough act τ (e τ)) (σ : L →+* K) :
    e σ = (embeddingEigenIdempotent hK hd act σ).asHom := by
  rw [← sum_comp_embeddingEigenIdempotent hK hd h σ, he, Category.id_comp]

variable (act σ)

/-- The **embedding eigensheaf** `M(σ)` of an `𝒪_S`-module `M` with an action of `𝓞 L`: the largest
submodule of `M` on which `𝓞 L` acts through `σ`. -/
@[expose]
def embeddingEigensheaf : S.Modules :=
  idempotentImage ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ)

/-- The inclusion `M(σ) ⟶ M`. -/
@[expose]
def embeddingEigensheafι : embeddingEigensheaf hK hd act σ ⟶ M :=
  idempotentImageι ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ)

/-- The projection `M ⟶ M(σ)`. -/
@[expose]
def embeddingEigensheafπ : M ⟶ embeddingEigensheaf hK hd act σ :=
  idempotentImageπ ((completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act).idem σ)

@[reassoc (attr := simp)]
theorem embeddingEigensheafι_comp_embeddingEigensheafπ :
    embeddingEigensheafι hK hd act σ ≫ embeddingEigensheafπ hK hd act σ = 𝟙 _ :=
  idempotentImageι_comp_idempotentImageπ _

@[reassoc (attr := simp)]
theorem embeddingEigensheafπ_comp_embeddingEigensheafι :
    embeddingEigensheafπ hK hd act σ ≫ embeddingEigensheafι hK hd act σ =
      (embeddingEigenIdempotent hK hd act σ).asHom :=
  idempotentImageπ_comp_idempotentImageι _

@[reassoc (attr := simp)]
theorem embeddingEigensheafι_comp_embeddingEigenIdempotent :
    embeddingEigensheafι hK hd act σ ≫ (embeddingEigenIdempotent hK hd act σ).asHom =
      embeddingEigensheafι hK hd act σ :=
  idempotentImageι_comp_self _

@[reassoc (attr := simp)]
theorem embeddingEigenIdempotent_comp_embeddingEigensheafπ :
    (embeddingEigenIdempotent hK hd act σ).asHom ≫ embeddingEigensheafπ hK hd act σ =
      embeddingEigensheafπ hK hd act σ :=
  self_comp_idempotentImageπ _

/-- `M(σ)` is a retract, that is, a direct summand, of `M`. -/
@[expose]
def embeddingEigensheafRetract : Retract (embeddingEigensheaf hK hd act σ) M :=
  idempotentImageRetract _

@[simp]
theorem embeddingEigensheafRetract_i :
    (embeddingEigensheafRetract hK hd act σ).i = embeddingEigensheafι hK hd act σ :=
  rfl

@[simp]
theorem embeddingEigensheafRetract_r :
    (embeddingEigensheafRetract hK hd act σ).r = embeddingEigensheafπ hK hd act σ :=
  rfl

instance : IsSplitMono (embeddingEigensheafι hK hd act σ) :=
  inferInstanceAs (IsSplitMono (idempotentImageι _))

instance : IsSplitEpi (embeddingEigensheafπ hK hd act σ) :=
  inferInstanceAs (IsSplitEpi (idempotentImageπ _))

/-- `𝓞 L` acts on `M(σ)` through `σ`. -/
theorem actsThrough_embeddingEigensheafι :
    ActsThrough act σ (embeddingEigensheafι hK hd act σ) :=
  (actsThrough_iff_comp_embeddingEigenIdempotent hK hd).2
    (embeddingEigensheafι_comp_embeddingEigenIdempotent ..)

variable {act σ}

/-- `M(σ)` is the **largest submodule of `M` on which `𝓞 L` acts through `σ`**: a morphism to `M`
factors through `M(σ)` if and only if `𝓞 L` acts on it through `σ`. The factorization is unique
because `M(σ) ⟶ M` is a monomorphism. -/
theorem exists_comp_embeddingEigensheafι_iff {f : N ⟶ M} :
    (∃ g, g ≫ embeddingEigensheafι hK hd act σ = f) ↔ ActsThrough act σ f :=
  (exists_comp_idempotentImageι_iff _ f).trans
    (actsThrough_iff_comp_embeddingEigenIdempotent hK hd).symm

/-- The factorization through `M(σ)` of a morphism to `M` on which `𝓞 L` acts through `σ`. -/
def embeddingEigensheafLift (f : N ⟶ M) (_ : ActsThrough act σ f) :
    N ⟶ embeddingEigensheaf hK hd act σ :=
  f ≫ embeddingEigensheafπ hK hd act σ

@[reassoc (attr := simp)]
theorem embeddingEigensheafLift_comp_embeddingEigensheafι (f : N ⟶ M) (hf : ActsThrough act σ f) :
    embeddingEigensheafLift hK hd f hf ≫ embeddingEigensheafι hK hd act σ = f := by
  rw [embeddingEigensheafLift, Category.assoc, embeddingEigensheafπ_comp_embeddingEigensheafι,
    hf.comp_embeddingEigenIdempotent]

variable (act)

/-- The inclusions and projections of the embedding eigensheaves, as a bicone with point `M`. -/
@[expose]
def embeddingEigensheafBicone : Bicone (embeddingEigensheaf hK hd act) :=
  idempotentImageBicone (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act)

@[simp]
theorem embeddingEigensheafBicone_pt : (embeddingEigensheafBicone hK hd act).pt = M :=
  rfl

/-- **The embedding eigensheaf decomposition** `M = ⨁_σ M(σ)`. -/
def embeddingEigensheafBiconeIsBilimit : (embeddingEigensheafBicone hK hd act).IsBilimit :=
  idempotentImageBiconeIsBilimit (completeOrthogonalIdempotents_embeddingEigenIdempotent hK hd act)

variable (σ)

@[simp]
theorem embeddingEigensheafBicone_ι :
    (embeddingEigensheafBicone hK hd act).ι σ = embeddingEigensheafι hK hd act σ :=
  rfl

@[simp]
theorem embeddingEigensheafBicone_π :
    (embeddingEigensheafBicone hK hd act).π σ = embeddingEigensheafπ hK hd act σ :=
  rfl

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
    have h := congrArg (fun g ↦ g.app U s) (actsThrough_embeddingEigensheafι hK hd act σ ℓ)
    simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h
    rw [h, ← Hom.app_smul, globalSectionsSmul_app]
    exact congrArg ((embeddingEigensheafι hK hd act σ).app U) (Scheme.Modules.smul_apply _ _)
  · intro h
    refine ⟨(embeddingEigensheafπ hK hd act σ).app U m, ?_⟩
    let := (baseRingToGlobalSections (𝓞 K) S).toAlgebra
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app,
      embeddingEigensheafπ_comp_embeddingEigensheafι, embeddingEigenIdempotent,
      tensorToEnd_app_apply act h, embeddingEval_embeddingIdempotent_self, map_one, one_smul]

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
  have h (τ : L →+* K) : ActsThrough actN τ ((embeddingEigenIdempotent hK hd act τ).asHom ≫ φ) :=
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

theorem embeddingEigensheafMap_comp (φ : M ⟶ N) (ψ : N ⟶ P)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom)
    (hψ : ∀ ℓ, (actN ℓ).asHom ≫ ψ = ψ ≫ (actP ℓ).asHom) :
    embeddingEigensheafMap hK hd σ (φ ≫ ψ)
        (fun ℓ ↦ by rw [reassoc_of% (hφ ℓ), hψ, Category.assoc]) =
      embeddingEigensheafMap hK hd σ φ hφ ≫ embeddingEigensheafMap hK hd σ ψ hψ := by
  rw [← cancel_mono (embeddingEigensheafι hK hd actP σ)]
  simp

end Functoriality

section BaseChange

variable {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))]

/-- The idempotents at the embeddings commute with base change. -/
@[simp]
theorem pullback_map_embeddingEigenIdempotent :
    (pullback f).map (embeddingEigenIdempotent hK hd act σ).asHom =
      (embeddingEigenIdempotent hK (isUnit_discr_of_hom f hd) (pullbackAction act f) σ).asHom := by
  refine eq_embeddingEigenIdempotent_of_sum_eq_id hK _
    (e := fun τ ↦ (pullback f).map (embeddingEigenIdempotent hK hd act τ).asHom) ?_
    (fun τ ↦ (actsThrough_embeddingEigenIdempotent hK hd act τ).pullback f) σ
  rw [← Functor.map_sum, sum_embeddingEigenIdempotent_asHom, CategoryTheory.Functor.map_id]

/-- **Base change of the embedding eigensheaves**: `f^* (M(σ)) ≅ (f^* M)(σ)`. -/
@[expose, simps hom inv]
def pullbackEmbeddingEigensheafIso :
    (pullback f).obj (embeddingEigensheaf hK hd act σ) ≅
      embeddingEigensheaf hK (isUnit_discr_of_hom f hd) (pullbackAction act f) σ where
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
@[reassoc]
theorem pullbackEmbeddingEigensheafIso_hom_comp_embeddingEigensheafι :
    (pullbackEmbeddingEigensheafIso hK hd act σ f).hom ≫ embeddingEigensheafι hK _ _ σ =
      (pullback f).map (embeddingEigensheafι hK hd act σ) := by
  rw [pullbackEmbeddingEigensheafIso_hom, Category.assoc,
    embeddingEigensheafπ_comp_embeddingEigensheafι,
    ((actsThrough_embeddingEigensheafι hK hd act σ).pullback f).comp_embeddingEigenIdempotent]

/-- The base change isomorphism is compatible with the projections from `f^* M`. -/
@[reassoc]
theorem pullback_map_embeddingEigensheafπ_comp_pullbackEmbeddingEigensheafIso_hom :
    (pullback f).map (embeddingEigensheafπ hK hd act σ) ≫
        (pullbackEmbeddingEigensheafIso hK hd act σ f).hom =
      embeddingEigensheafπ hK (isUnit_discr_of_hom f hd) (pullbackAction act f) σ := by
  rw [pullbackEmbeddingEigensheafIso_hom, ← Functor.map_comp_assoc,
    embeddingEigensheafπ_comp_embeddingEigensheafι, pullback_map_embeddingEigenIdempotent,
    embeddingEigenIdempotent_comp_embeddingEigensheafπ]

/-- The base change isomorphism is natural in `𝓞 L`-equivariant morphisms. -/
@[reassoc]
theorem pullbackEmbeddingEigensheafIso_hom_naturality (φ : M ⟶ N)
    (hφ : ∀ ℓ, (act ℓ).asHom ≫ φ = φ ≫ (actN ℓ).asHom) :
    (pullback f).map (embeddingEigensheafMap hK hd σ φ hφ) ≫
        (pullbackEmbeddingEigensheafIso hK hd actN σ f).hom =
      (pullbackEmbeddingEigensheafIso hK hd act σ f).hom ≫
        embeddingEigensheafMap hK (isUnit_discr_of_hom f hd) σ ((pullback f).map φ)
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
