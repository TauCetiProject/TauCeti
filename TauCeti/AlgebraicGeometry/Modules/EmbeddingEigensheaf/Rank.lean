/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.EmbeddingEigensheaf
public import TauCeti.AlgebraicGeometry.Modules.RingAction.Free
import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.Rank.Biproduct
import TauCeti.LinearAlgebra.Basis.Pi

/-!
# Ranks of the embedding eigensheaves

Let `L` be a number field with discriminant `d_L`, let `K` be a field of characteristic zero
receiving all `[L : ℚ]` embeddings of `L`, and let `S` be a scheme over `𝓞 K[1/d_L]`. A finite
locally free sheaf `M` on `S` with an action of `𝓞 L` is the direct sum of its embedding
eigensheaves `M(σ)`, which are finite locally free. This file studies their ranks, as locally
constant functions on `S`.

The ranks of the `M(σ)` add up to the rank of `M`. They detect the structure of `M` over
`𝒪_S ⊗ 𝓞 L`: near a point `x`, the sheaf `M` is free of rank `r` over `𝒪_S ⊗ 𝓞 L` if and only if
every `M(σ)` has rank `r` at `x`. Indeed the sections of `M` over an affine open `U` are the product
of the sections of the `M(σ)`, compatibly with the splitting `Γ(S, U) ⊗ 𝓞 L ≃ ∏_σ Γ(S, U)`.

A set `Φ` of embeddings is the *embedding type* of `M` if `M(σ)` is invertible for `σ ∈ Φ` and zero
for `σ ∉ Φ`. For the Lie algebra of an abelian scheme with an action of `𝓞 L` and for `Φ` a CM type,
this is the condition that the abelian scheme has CM type `Φ`. On a nonempty scheme the embedding
type is unique, namely the set of `σ` with `M(σ) ≠ 0`; on a connected scheme it exists as soon as
no `M(σ)` has rank greater than one.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsEmbeddingEquiv`: the sections of `M` over an open are
  the product of the sections of the `M(σ)`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigenRank`: the rank of `M(σ)`, as a locally constant
  function on `S`.
* `AlgebraicGeometry.Scheme.Modules.HasEmbeddingType`: `M(σ)` is invertible for `σ ∈ Φ` and zero for
  `σ ∉ Φ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.embeddingEigensheafπ_app_sectionsTensorAction`: the projection
  `M ⟶ M(σ)` carries the action of `Γ(S, U) ⊗ 𝓞 L` on sections to multiplication through `σ`.
* `AlgebraicGeometry.Scheme.Modules.sum_embeddingEigenRank_apply`: the ranks of the `M(σ)` add up to
  the rank of `M`.
* `AlgebraicGeometry.Scheme.Modules.isTensorFreeAt_iff_forall_embeddingEigenRank_eq`: `M` is free of
  rank `r` over `𝒪_S ⊗ 𝓞 L` near `x` if and only if every `M(σ)` has rank `r` at `x`.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigenRank_eq_of_iso` and
  `AlgebraicGeometry.Scheme.Modules.hasEmbeddingType_iff_of_iso`: invariance under equivariant
  isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.embeddingEigenRank_pullbackAction`: the ranks commute with base
  change.
* `AlgebraicGeometry.Scheme.Modules.HasEmbeddingType.eq_setOf_not_isZero` and
  `AlgebraicGeometry.Scheme.Modules.hasEmbeddingType_setOf_not_isZero`: uniqueness and existence of
  the embedding type.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4, §1.1,
  the splitting of `O_L ⊗ R`, p. 6; Definition 1.8, p. 9, abelian schemes with complex
  multiplication by `O_L`; Proposition 1.11, p. 10, their CM type, through the summands
  `Lie(A/R)(σ)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry NumberField TauCeti TauCeti.NumberField
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {L : Type*} {K : Type u} [Field L] [Field K] [NumberField L] [CharZero K]
variable {S : Scheme.{u}} [S.Over (Spec (.of (𝓞 K)))] {M : S.Modules}
variable (hK : Fintype.card (L →+* K) = Module.finrank ℚ L)
variable (hd : IsUnit ((discr L : ℤ) : Γ(S, ⊤)))
variable (act : 𝓞 L →+* End M)

/-! ### Sections over an open -/

section Sections

/-- The sections of `M` over an open `U` are the product of the sections of the embedding
eigensheaves `M(σ)`, through the projections `M ⟶ M(σ)`. -/
def sectionsEmbeddingEquiv (U : S.Opens) :
    Γ(M, U) ≃ₗ[Γ(S, U)] ∀ σ, Γ(embeddingEigensheaf hK hd act σ, U) :=
  -- The point of `embeddingEigensheafBicone` is `M` by definition (`embeddingEigensheafBicone_pt`).
  sectionsLinearEquivPi (embeddingEigensheafBiconeIsBilimit hK hd act) U

@[simp]
theorem sectionsEmbeddingEquiv_apply (U : S.Opens) (m : Γ(M, U)) (σ : L →+* K) :
    sectionsEmbeddingEquiv hK hd act U m σ = (embeddingEigensheafπ hK hd act σ).app U m :=
  sectionsLinearEquivPi_apply (embeddingEigensheafBiconeIsBilimit hK hd act) U m σ

@[simp]
theorem sectionsEmbeddingEquiv_symm_apply (U : S.Opens)
    (t : ∀ σ, Γ(embeddingEigensheaf hK hd act σ, U)) :
    (sectionsEmbeddingEquiv hK hd act U).symm t =
      ∑ σ, (embeddingEigensheafι hK hd act σ).app U (t σ) :=
  sectionsLinearEquivPi_symm_apply (embeddingEigensheafBiconeIsBilimit hK hd act) U t

/-- On sections over `U`, the projection `M ⟶ M(σ)` carries the action of `t : Γ(S, U) ⊗ 𝓞 L` to
multiplication by `σ(t)`. -/
theorem embeddingEigensheafπ_app_sectionsTensorAction (σ : L →+* K) (U : S.Opens)
    (t : Γ(S, U) ⊗[ℤ] 𝓞 L) (m : Γ(M, U)) :
    letI := S.algebraOfOver (𝓞 K) U
    (embeddingEigensheafπ hK hd act σ).app U (sectionsTensorAction act U t m) =
      embeddingEval L K Γ(S, U) σ t • (embeddingEigensheafπ hK hd act σ).app U m := by
  let := S.algebraOfOver (𝓞 K) U
  induction t using TensorProduct.inductionOn with
  | tmul s ℓ =>
    have h := congrArg (fun f ↦ f.app U m) (act_comp_embeddingEigensheafπ hK hd act σ ℓ)
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, globalSectionsSmul_app] at h
    rw [sectionsTensorAction_tmul_apply, Hom.app_smul, h, embeddingEval_tmul, mul_smul,
      embeddingRingHom_apply_eq_map_embeddingGlobalSection]
    -- `smul_apply` evaluates the underlying additive map, which is by definition the evaluation of
    -- the morphism of `Ab` in the goal.
    exact congrArg (s • ·) (Scheme.Modules.smul_apply _ _)
  | add s t hs ht => rw [map_add, LinearMap.add_apply, map_add, hs, ht, map_add, add_smul]

/-- The sections of `M` over an open `U` have a basis over `Γ(S, U) ⊗ 𝓞 L` indexed by `ι` if and
only if, for every embedding `σ`, the sections of `M(σ)` over `U` have a basis over `Γ(S, U)`
indexed by `ι`. -/
theorem nonempty_basis_sectionsTensorModule_iff (U : S.Opens) (ι : Type*) :
    (letI := sectionsTensorModule act U; Nonempty (Module.Basis ι (Γ(S, U) ⊗[ℤ] 𝓞 L) Γ(M, U))) ↔
      ∀ σ, Nonempty (Module.Basis ι Γ(S, U) Γ(embeddingEigensheaf hK hd act σ, U)) := by
  let := S.algebraOfOver (𝓞 K) U
  let := sectionsTensorModule act U
  have hdU : IsUnit ((discr L : ℤ) : Γ(S, U)) := by
    simpa using hd.map (S.presheaf.map U.leTop.op).hom
  refine Module.Basis.nonempty_iff_forall_nonempty_of_pi
    (embeddingSplittingEquiv hK hdU : Γ(S, U) ⊗[ℤ] 𝓞 L ≃+* ((L →+* K) → Γ(S, U)))
    (sectionsEmbeddingEquiv hK hd act U : Γ(M, U) ≃+ ∀ σ, Γ(embeddingEigensheaf hK hd act σ, U))
    fun t m ↦ funext fun σ ↦ ?_
  have h := embeddingEigensheafπ_app_sectionsTensorAction hK hd act σ U t m
  rw [← embeddingSplitting_apply, ← embeddingSplittingEquiv_apply hK hdU] at h
  rw [sectionsTensorModule_smul]
  simpa using h

end Sections

/-! ### Ranks -/

section Rank

variable (hM : isFiniteLocallyFree S M) (σ : L →+* K)

/-- The rank of the embedding eigensheaf `M(σ)` of a finite locally free sheaf `M` with an action of
`𝓞 L`, as a locally constant function on `S`. -/
def embeddingEigenRank : LocallyConstant S ℕ :=
  FiniteLocallyFreeSheaf.rank
    ⟨embeddingEigensheaf hK hd act σ, isFiniteLocallyFree_embeddingEigensheaf hK hd act σ hM⟩

theorem embeddingEigenRank_def :
    embeddingEigenRank hK hd act hM σ = FiniteLocallyFreeSheaf.rank
      ⟨embeddingEigensheaf hK hd act σ, isFiniteLocallyFree_embeddingEigensheaf hK hd act σ hM⟩ :=
  (rfl)

/-- **The ranks of the embedding eigensheaves add up to the rank of `M`.** -/
theorem sum_embeddingEigenRank_apply (x : S) :
    ∑ τ, embeddingEigenRank hK hd act hM τ x = FiniteLocallyFreeSheaf.rank ⟨M, hM⟩ x :=
  -- `Iso.refl M` is an isomorphism to the point of the bicone, which is `M` by definition.
  (FiniteLocallyFreeSheaf.rank_apply_eq_sum_of_isBilimit
    (E := fun τ ↦ ⟨embeddingEigensheaf hK hd act τ,
      isFiniteLocallyFree_embeddingEigensheaf hK hd act τ hM⟩)
    (F := ⟨M, hM⟩) (embeddingEigensheafBiconeIsBilimit hK hd act) (Iso.refl M) x).symm

/-- `M(σ)` is zero if and only if its rank is zero at every point. -/
theorem isZero_embeddingEigensheaf_iff :
    IsZero (embeddingEigensheaf hK hd act σ) ↔ ∀ x, embeddingEigenRank hK hd act hM σ x = 0 :=
  FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero ⟨_, _⟩

/-- `M(σ)` is invertible if and only if its rank is one at every point. -/
theorem isInvertible_embeddingEigensheaf_iff :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S (embeddingEigensheaf hK hd act σ) ↔
      ∀ x, embeddingEigenRank hK hd act hM σ x = 1 :=
  FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨_, _⟩

/-- **Local freeness over `𝒪_S ⊗ 𝓞 L`**: a finite locally free sheaf `M` with an action of `𝓞 L` is
free of rank `r` over `𝒪_S ⊗ 𝓞 L` near `x` if and only if every embedding eigensheaf `M(σ)` has rank
`r` at `x`. -/
theorem isTensorFreeAt_iff_forall_embeddingEigenRank_eq {r : ℕ} {x : S} :
    IsTensorFreeAt act r x ↔ ∀ τ, embeddingEigenRank hK hd act hM τ x = r := by
  let E (τ : L →+* K) : FiniteLocallyFreeSheaf S :=
    ⟨embeddingEigensheaf hK hd act τ, isFiniteLocallyFree_embeddingEigensheaf hK hd act τ hM⟩
  rw [isTensorFreeAt_iff]
  constructor
  · rintro ⟨U, hU, hxU, hb⟩ τ
    obtain ⟨b⟩ := (nonempty_basis_sectionsTensorModule_iff hK hd act U (Fin r)).1 hb τ
    exact ((E τ).rank_apply_eq_natCard_of_basis_sections hU hxU b).trans (Nat.card_fin r)
  · intro h
    obtain ⟨U, hU, hxU, -, hb⟩ :=
      FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections_pi E (W := ⊤) (x := x) trivial
    exact ⟨U, hU, hxU, (nonempty_basis_sectionsTensorModule_iff hK hd act U (Fin r)).2 fun τ ↦
      ⟨(hb τ).some.reindex (finCongr (h τ))⟩⟩

/-- The ranks of the embedding eigensheaves are invariant under `𝓞 L`-equivariant isomorphisms. -/
theorem embeddingEigenRank_eq_of_iso {N : S.Modules} {actN : 𝓞 L →+* End N}
    (hN : isFiniteLocallyFree S N) (e : M ≅ N)
    (he : ∀ ℓ, (act ℓ).asHom ≫ e.hom = e.hom ≫ (actN ℓ).asHom) :
    embeddingEigenRank hK hd act hM σ = embeddingEigenRank hK hd actN hN σ :=
  FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, _⟩) (F := ⟨_, _⟩)
    (embeddingEigensheafIso hK hd σ e he)

/-- **Base change of the ranks**: the rank of `(f^* M)(σ)` at `t` is the rank of `M(σ)` at `f t`. -/
@[simp]
theorem embeddingEigenRank_pullbackAction {T : Scheme.{u}} [T.Over (Spec (.of (𝓞 K)))]
    (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))] (t : T) :
    embeddingEigenRank hK (f.isUnit_intCast hd) (pullbackAction act f)
        (isFiniteLocallyFree_pullback f hM) σ t = embeddingEigenRank hK hd act hM σ (f t) := by
  have h := isFiniteLocallyFree_embeddingEigensheaf hK hd act σ hM
  rw [embeddingEigenRank_def, embeddingEigenRank_def,
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply f ⟨_, h⟩ (isFiniteLocallyFree_pullback f h),
    FiniteLocallyFreeSheaf.rank_eq_of_iso
      (F := ⟨_, isFiniteLocallyFree_pullback f h⟩)
      (pullbackEmbeddingEigensheafIso hK hd act σ f).symm]

end Rank

/-! ### Embedding types -/

section EmbeddingType

variable (Φ : Set (L →+* K))

/-- The sheaf `M`, with its action of `𝓞 L`, has **embedding type** `Φ`, a set of embeddings of `L`:
the eigensheaf `M(σ)` is invertible for `σ ∈ Φ` and zero for `σ ∉ Φ`. For `M = Lie(A/S)` and `Φ` a
CM type, this is the condition that the abelian scheme `A` has CM type `Φ`; compare Kings–Sprang,
Definition 1.8 and Proposition 1.11. -/
def HasEmbeddingType : Prop :=
  ∀ σ, (σ ∈ Φ → TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
      (embeddingEigensheaf hK hd act σ)) ∧
    (σ ∉ Φ → IsZero (embeddingEigensheaf hK hd act σ))

variable {hK hd act Φ}

theorem hasEmbeddingType_iff :
    HasEmbeddingType hK hd act Φ ↔
      ∀ σ, (σ ∈ Φ → TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
          (embeddingEigensheaf hK hd act σ)) ∧
        (σ ∉ Φ → IsZero (embeddingEigensheaf hK hd act σ)) :=
  Iff.rfl

/-- The embedding type is invariant under `𝓞 L`-equivariant isomorphisms. -/
theorem hasEmbeddingType_iff_of_iso {N : S.Modules} {actN : 𝓞 L →+* End N} (e : M ≅ N)
    (he : ∀ ℓ, (act ℓ).asHom ≫ e.hom = e.hom ≫ (actN ℓ).asHom) :
    HasEmbeddingType hK hd act Φ ↔ HasEmbeddingType hK hd actN Φ :=
  forall_congr' fun σ ↦
    let E := embeddingEigensheafIso hK hd σ e he
    and_congr (imp_congr_right fun _ ↦ ObjectProperty.prop_iff_of_iso _ E)
      (imp_congr_right fun _ ↦ E.isZero_iff)

/-- A finite locally free sheaf has embedding type `Φ` if and only if the rank of `M(σ)` is one for
`σ ∈ Φ` and zero for `σ ∉ Φ`. -/
theorem hasEmbeddingType_iff_forall_embeddingEigenRank_eq (hM : isFiniteLocallyFree S M) :
    HasEmbeddingType hK hd act Φ ↔
      ∀ σ x, embeddingEigenRank hK hd act hM σ x = Φ.indicator 1 σ := by
  refine forall_congr' fun σ ↦ ?_
  by_cases hσ : σ ∈ Φ
  · simpa [hσ] using isInvertible_embeddingEigensheaf_iff hK hd act hM σ
  · simpa [hσ] using isZero_embeddingEigensheaf_iff hK hd act hM σ

/-- A sheaf with an embedding type is finite locally free. -/
theorem HasEmbeddingType.isFiniteLocallyFree (h : HasEmbeddingType hK hd act Φ) :
    isFiniteLocallyFree S M := by
  refine isFiniteLocallyFree_of_forall_embeddingEigensheaf hK hd act fun σ ↦ ?_
  by_cases hσ : σ ∈ Φ
  · exact S.isInvertible_le_isFiniteLocallyFree _ ((h σ).1 hσ)
  · exact (Scheme.Modules.isFiniteLocallyFree S).prop_of_isZero ((h σ).2 hσ)

/-- The rank of a sheaf of embedding type `Φ` is the number of elements of `Φ`. -/
theorem HasEmbeddingType.rank_apply (h : HasEmbeddingType hK hd act Φ) (x : S) :
    FiniteLocallyFreeSheaf.rank ⟨M, h.isFiniteLocallyFree⟩ x = Φ.ncard := by
  classical
  rw [← sum_embeddingEigenRank_apply hK hd act h.isFiniteLocallyFree]
  simp only [(hasEmbeddingType_iff_forall_embeddingEigenRank_eq h.isFiniteLocallyFree).1 h,
    Set.indicator_apply, Pi.one_apply, Finset.sum_boole, Nat.cast_id]
  rw [Set.ncard_eq_toFinset_card', Set.filter_mem_univ_eq_toFinset]

/-- **Uniqueness of the embedding type**: over a nonempty scheme it is the set of `σ` with
`M(σ) ≠ 0`. -/
theorem HasEmbeddingType.eq_setOf_not_isZero [Nonempty S] (h : HasEmbeddingType hK hd act Φ) :
    Φ = {σ | ¬ IsZero (embeddingEigensheaf hK hd act σ)} := by
  ext σ
  refine ⟨fun hσ ↦ ?_, not_imp_comm.1 (h σ).2⟩
  have := (h σ).1 hσ
  exact not_isZero_of_isInvertible _

/-- Over a nonempty scheme, a sheaf has at most one embedding type. -/
theorem HasEmbeddingType.unique [Nonempty S] {Ψ : Set (L →+* K)}
    (h : HasEmbeddingType hK hd act Φ) (h' : HasEmbeddingType hK hd act Ψ) : Φ = Ψ :=
  h.eq_setOf_not_isZero.trans h'.eq_setOf_not_isZero.symm

/-- **Existence of the embedding type**: over a connected scheme, a finite locally free sheaf all of
whose embedding eigensheaves have rank at most one has an embedding type. -/
theorem hasEmbeddingType_setOf_not_isZero [PreconnectedSpace S] (hM : isFiniteLocallyFree S M)
    (h : ∀ σ x, embeddingEigenRank hK hd act hM σ x ≤ 1) :
    HasEmbeddingType hK hd act {σ | ¬ IsZero (embeddingEigensheaf hK hd act σ)} := by
  refine fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ not_not.1 hσ⟩
  rw [Set.mem_ofPred_eq, isZero_embeddingEigensheaf_iff hK hd act hM, not_forall] at hσ
  obtain ⟨x, hx⟩ := hσ
  refine (isInvertible_embeddingEigensheaf_iff hK hd act hM σ).2 fun y ↦ ?_
  rw [(embeddingEigenRank hK hd act hM σ).apply_eq_of_preconnectedSpace y x]
  exact le_antisymm (h σ x) (Nat.one_le_iff_ne_zero.2 hx)

/-- A finite locally free sheaf is free of rank one over `𝒪_S ⊗ 𝓞 L` near every point if and only if
its embedding type consists of all the embeddings of `L`. -/
theorem hasEmbeddingType_univ_iff_forall_isTensorFreeAt (hM : isFiniteLocallyFree S M) :
    HasEmbeddingType hK hd act Set.univ ↔ ∀ x, IsTensorFreeAt act 1 x := by
  simp only [hasEmbeddingType_iff_forall_embeddingEigenRank_eq hM,
    isTensorFreeAt_iff_forall_embeddingEigenRank_eq hK hd act hM, Set.indicator_univ, Pi.one_apply]
  exact forall_comm

/-- The embedding type is preserved by base change. -/
theorem HasEmbeddingType.pullbackAction (h : HasEmbeddingType hK hd act Φ) {T : Scheme.{u}}
    [T.Over (Spec (.of (𝓞 K)))] (f : T ⟶ S) [f.IsOver (Spec (.of (𝓞 K)))] :
    HasEmbeddingType hK (f.isUnit_intCast hd) (pullbackAction act f) Φ := by
  have hM := h.isFiniteLocallyFree
  rw [hasEmbeddingType_iff_forall_embeddingEigenRank_eq (isFiniteLocallyFree_pullback f hM)]
  intro σ t
  rw [embeddingEigenRank_pullbackAction hK hd act hM σ f t]
  exact (hasEmbeddingType_iff_forall_embeddingEigenRank_eq hM).1 h σ (f t)

end EmbeddingType

end AlgebraicGeometry.Scheme.Modules
