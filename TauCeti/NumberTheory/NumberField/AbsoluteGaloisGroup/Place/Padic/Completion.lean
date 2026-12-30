/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Decomposition and inertia groups via the local completion

Let `K` be a number field, `v` a finite place of `K` with completion `K_v`, and `Q` a prime ideal
of the integral closure of `𝓞 K` in `K^alg` lying over `v`. An embedding
`τ : Kˢ →ₐ[K] K_vˢ` of separable closures induces a map
`TauCeti.absoluteGaloisGroupMap τ : G_{K_v} → G_K` (read on Mathlib's absolute Galois groups
through `TauCeti.absoluteGaloisGroupRestrictEquiv`).

Composing the two gives the *decomposition map* `v.decompositionMap τ : G_{K_v} → G_K`. This file
shows that the decomposition and inertia groups of the primes `Q` over `v` are exactly the images of
`G_{K_v}` and of its inertia group along the decomposition maps, as `τ` varies.

For the embedding attached to `Q`, choose `e : K^alg →+* PadicAlgCl p` whose pullback of
`PadicAlgCl.integerValuationSubring p` is the valuation subring at `Q`. It induces an isomorphism
`G_{K_v} ≃ D_Q` that matches the inertia groups
(`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`), and it embeds `K^alg` in
`K_v^alg` (`TauCeti.PadicAlgCl.toAlgebraicClosureAdicCompletion`). For `τ` the restriction of that
embedding to the separable closures (`AlgHom.restrictSeparableClosure`), the decomposition map is
this isomorphism. Any other embedding differs from `τ` by an element of `G_K`, which conjugates the
decomposition map and moves `Q`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.decompositionMap`: the map `G_{K_v} → G_K` along `τ`.
* `IsDedekindDomain.HeightOneSpectrum.localRestriction`: the restriction of a homomorphism from
  `G_K` to `G_{K_v}` along `τ`.
* `IsDedekindDomain.HeightOneSpectrum.localAction`: the action of `G_{K_v}` on a `G_K`-module along
  `τ`.
* `IsDedekindDomain.HeightOneSpectrum.smulLocalActionHom`: the action of `g ∈ G_K` as an equivariant
  map between the local actions along two embeddings, for `g` conjugating the decomposition maps.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_decompositionMap_eq_conj`: the decomposition maps along
  two embeddings are conjugate in `G_K`.
* `IsDedekindDomain.HeightOneSpectrum.exists_range_decompositionMap_eq`: for every prime `Q` over
  `v` there is an embedding `τ` whose decomposition map has image `D_Q` and maps inertia onto `I_Q`.
* `IsDedekindDomain.HeightOneSpectrum.exists_isMaximal_range_decompositionMap_eq`: for every
  embedding `τ` there is a maximal ideal `Q` over `v` with these two properties.
* `exists_decompositionGroup_eq_map_conj_range_absoluteGaloisGroup_map`, in the same namespace:
  `D_Q` is conjugate in `G_K` to the image of Mathlib's `Field.absoluteGaloisGroup.map`.
-/

public section

noncomputable section

open NumberField PadicAlgCl TauCeti TauCeti.GaloisRep TauCeti.PadicAlgCl
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

variable (v : HeightOneSpectrum (𝓞 K))

section DecompositionMap

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The decomposition map at a finite place.** For a finite place `v` of a number field `K` and an
embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures, the continuous homomorphism `G_{K_v} → G_K`
given by restriction along `τ`, with values in Mathlib's `Field.absoluteGaloisGroup K`. Its image is
a decomposition group above `v`
(`IsDedekindDomain.HeightOneSpectrum.exists_isMaximal_range_decompositionMap_eq`). -/
def decompositionMap : AbsoluteGaloisGroup (v.adicCompletion K) →ₜ* Field.absoluteGaloisGroup K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.toContinuousMonoidHom.comp (absoluteGaloisGroupMap τ)

theorem decompositionMap_apply (σ : AbsoluteGaloisGroup (v.adicCompletion K)) :
    v.decompositionMap τ σ =
      (absoluteGaloisGroupRestrictEquiv K).symm (absoluteGaloisGroupMap τ σ) :=
  (rfl)

@[simp]
theorem absoluteGaloisGroupRestrictEquiv_decompositionMap
    (σ : AbsoluteGaloisGroup (v.adicCompletion K)) :
    absoluteGaloisGroupRestrictEquiv K (v.decompositionMap τ σ) = absoluteGaloisGroupMap τ σ :=
  (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _

/-- **Changing the embedding conjugates the decomposition map**: precomposing `τ` with the
restriction of `g ∈ G_K` to `Kˢ` replaces `v.decompositionMap τ σ` by `g⁻¹ * _ * g`. -/
theorem decompositionMap_comp (g : Field.absoluteGaloisGroup K)
    (σ : AbsoluteGaloisGroup (v.adicCompletion K)) :
    v.decompositionMap (τ.comp (absoluteGaloisGroupRestrictEquiv K g :
      SeparableClosure K →ₐ[K] SeparableClosure K)) σ = g⁻¹ * v.decompositionMap τ σ * g :=
  (absoluteGaloisGroupRestrictEquiv K).injective <| by simp [absoluteGaloisGroupMap_comp]

/-- The decomposition maps along two embeddings are conjugate by an element of `G_K`. -/
theorem exists_decompositionMap_eq_conj
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ∃ g : Field.absoluteGaloisGroup K, ∀ σ : AbsoluteGaloisGroup (v.adicCompletion K),
      v.decompositionMap τ' σ = g⁻¹ * v.decompositionMap τ σ * g := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  obtain ⟨g, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective h
  exact ⟨g, v.decompositionMap_comp τ g⟩

section LocalRestriction

variable {H : Type*} [Monoid H]

/-- **The restriction to a decomposition group.** The restriction of a homomorphism `ρ` from `G_K`
to the absolute Galois group of `K_v`, along the decomposition map attached to
`τ : Kˢ →ₐ[K] K_vˢ`. -/
def localRestriction (ρ : Field.absoluteGaloisGroup K →* H) :
    Field.absoluteGaloisGroup (v.adicCompletion K) →* H :=
  ρ.comp ((v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
    Field.absoluteGaloisGroup K).comp (absoluteGaloisGroupRestrictEquiv _).toMonoidHom)

/-- The defining formula of `localRestriction`, as an equality of homomorphisms. -/
theorem localRestriction_def (ρ : Field.absoluteGaloisGroup K →* H) :
    v.localRestriction τ ρ = ρ.comp ((v.decompositionMap τ :
      AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K).comp
        (absoluteGaloisGroupRestrictEquiv _).toMonoidHom) :=
  (rfl)

@[simp]
theorem localRestriction_apply (ρ : Field.absoluteGaloisGroup K →* H)
    (σ : Field.absoluteGaloisGroup (v.adicCompletion K)) :
    v.localRestriction τ ρ σ =
      ρ (v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ)) :=
  (rfl)

/-- The restriction to `G_{K_v}` of a locally constant homomorphism is locally constant. -/
theorem isLocallyConstant_localRestriction {ρ : Field.absoluteGaloisGroup K →* H}
    (hρ : IsLocallyConstant ρ) : IsLocallyConstant (v.localRestriction τ ρ) := by
  rw [localRestriction, MonoidHom.coe_comp]
  exact hρ.comp_continuous ((v.decompositionMap τ).continuous.comp
    (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).continuous)

end LocalRestriction

section LocalAction

variable (M : Type*) [AddMonoid M] [DistribMulAction (Field.absoluteGaloisGroup K) M]

/-- The action of `G_{K_v}` on a `G_K`-module through the decomposition map along `τ`. -/
@[instance_reducible]
def localAction : DistribMulAction (AbsoluteGaloisGroup (v.adicCompletion K)) M :=
  DistribMulAction.compHom M (v.decompositionMap τ :
    AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K)

variable {M} in
/-- An element of `G_{K_v}` acts through its image under the decomposition map. -/
@[simp]
theorem localAction_smul_def (σ : AbsoluteGaloisGroup (v.adicCompletion K)) (m : M) :
    letI := v.localAction τ M
    σ • m = v.decompositionMap τ σ • m :=
  (rfl)

/-- The action `localAction` is continuous. -/
theorem continuousSMul_localAction [TopologicalSpace M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] :
    letI := v.localAction τ M
    ContinuousSMul (AbsoluteGaloisGroup (v.adicCompletion K)) M :=
  MulAction.continuousSMul_compHom (v.decompositionMap τ).continuous

/-- Scalars that commute with the action of `G_K` commute with the action `localAction`. -/
theorem smulCommClass_localAction (k : Type*) [SMul k M]
    [SMulCommClass (Field.absoluteGaloisGroup K) k M] :
    letI := v.localAction τ M
    SMulCommClass k (AbsoluteGaloisGroup (v.adicCompletion K)) M :=
  letI := v.localAction τ M
  ⟨fun a σ m ↦ by
    rw [localAction_smul_def, localAction_smul_def, smul_comm (v.decompositionMap τ σ)]⟩

variable {τ} {τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)}
  (g : Field.absoluteGaloisGroup K)
  (hg : ∀ σ, v.decompositionMap τ' σ = g⁻¹ * v.decompositionMap τ σ * g)

/-- **Comparison of the local actions along two embeddings.** If the decomposition map along `τ'`
is the conjugate by `g⁻¹` of the one along `τ`, then `m ↦ g • m` is equivariant from the action
along `τ'` to the action along `τ`. -/
def smulLocalActionHom :
    @DistribMulActionHom _ _ _ _ (.id (AbsoluteGaloisGroup (v.adicCompletion K)))
      M _ (v.localAction τ' M) M _ (v.localAction τ M) :=
  -- The source and the target are the same type `M`, so their instances are given by hand.
  letI src := v.localAction τ' M
  letI tgt := v.localAction τ M
  @DistribMulActionHom.mk _ _ _ _ _ M _ src M _ tgt
    (@MulActionHom.mk _ _ _ M src.toSMul M tgt.toSMul (g • ·) fun σ m ↦
      (congrArg (g • ·) (v.localAction_smul_def τ' σ m)).trans
        (.trans (by simp [hg, mul_smul]) (v.localAction_smul_def τ σ (g • m)).symm))
    (smul_zero g) (smul_add g)

variable {M} in
/-- The map `smulLocalActionHom` is multiplication by `g`. -/
@[simp]
theorem smulLocalActionHom_apply (m : M) : v.smulLocalActionHom M g hg m = g • m :=
  (rfl)

end LocalAction

end DecompositionMap

/-- **Decomposition and inertia groups arise from the local Galois group.** For a finite place `v`
of a number field `K` and a prime `Q` of the integral closure of `𝓞 K` in `K^alg` lying over `v`,
there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures whose decomposition map
`G_{K_v} → G_K` has image `decompositionGroup K Q` and maps the inertia group of `K_v` onto
`inertiaGroup K Q`. -/
theorem exists_range_decompositionMap_eq
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
        Field.absoluteGaloisGroup K).range = decompositionGroup K Q ∧
      (separableClosureInertiaSubgroup (v.adicCompletion K)).map
        (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
          Field.absoluteGaloisGroup K) = inertiaGroup K Q := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q
  rw [← hv]
  refine ⟨(toAlgebraicClosureAdicCompletion K e).restrictSeparableClosure, ?_⟩
  -- Along this embedding the decomposition map is the isomorphism `G_{K_v} ≃ D_Q`.
  have hmap (σ : Field.absoluteGaloisGroup _) :
      decompositionMap _ (toAlgebraicClosureAdicCompletion K e).restrictSeparableClosure
        (absoluteGaloisGroupRestrictEquiv _ σ) =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val :=
    (ContinuousMulEquiv.symm_apply_eq _).mpr <|
      (absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff _).mpr fun x ↦
        (toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
          K e σ x).symm
  have hD (g : Field.absoluteGaloisGroup K) (hg : g ∈ decompositionGroup K Q) :
      ∃ σ, (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val = g := by
    rw [decompositionGroup_eq_decompositionSubgroup, ← he] at hg
    obtain ⟨σ, hσ⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective ⟨g, hg⟩
    exact ⟨σ, congrArg Subtype.val hσ⟩
  -- It matches the inertia groups.
  have hI (σ : Field.absoluteGaloisGroup _) : σ ∈ inertiaSubgroup _ ↔
      (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val ∈ inertiaGroup K Q := by
    rw [mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e,
      inertiaGroup_eq_map_inertiaSubgroup, ← he]
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).symm
  refine ⟨SetLike.ext fun g ↦ ⟨?_, fun hg ↦ ?_⟩, SetLike.ext fun g ↦ ⟨?_, fun hg ↦ ?_⟩⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv _).surjective σ
    rw [decompositionGroup_eq_decompositionSubgroup, ← he]
    exact (hmap σ).symm ▸ (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).property
  · obtain ⟨σ, rfl⟩ := hD g hg
    exact ⟨_, hmap σ⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv _).surjective σ
    exact (hmap σ).symm ▸ (hI σ).1
      (absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.1 hσ)
  · obtain ⟨σ, rfl⟩ := hD g (Ideal.inertia_le_stabilizer Q hg)
    exact ⟨_, absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.2
      ((hI σ).2 hg), hmap σ⟩

/-- **Every embedding induces a prime.** For a finite place `v` of a number field `K` and any
embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures, there is a maximal ideal `Q` of the integral
closure of `𝓞 K` in `K^alg` over `v` such that the decomposition map `G_{K_v} → G_K` along `τ` has
image `decompositionGroup K Q` and maps the inertia group of `K_v` onto `inertiaGroup K Q`. -/
theorem exists_isMaximal_range_decompositionMap_eq
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ∃ Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K)), Q.IsMaximal ∧
      Q.under (𝓞 K) = v.asIdeal ∧
      (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
        Field.absoluteGaloisGroup K).range = decompositionGroup K Q ∧
      (separableClosureInertiaSubgroup (v.adicCompletion K)).map
        (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
          Field.absoluteGaloisGroup K) = inertiaGroup K Q := by
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 K) (AlgebraicClosure K)) v.asIdeal
  obtain ⟨τ₀, hD, hI⟩ := v.exists_range_decompositionMap_eq Q
  -- `τ` differs from the embedding `τ₀` attached to `Q` by some `g ∈ G_K`, and induces `g⁻¹ • Q`.
  obtain ⟨g, hg⟩ := v.exists_decompositionMap_eq_conj τ₀ τ
  have hconj : (v.decompositionMap τ :
      AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K) =
      (MulAut.conj g⁻¹).toMonoidHom.comp (v.decompositionMap τ₀ :
        AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K) :=
    MonoidHom.ext fun σ ↦ by simp [hg]
  refine ⟨g⁻¹ • Q, inferInstance, ?_, ?_, ?_⟩
  · rw [Ideal.under_smul, ← Ideal.over_def Q v.asIdeal]
  · rw [hconj, MonoidHom.range_comp, hD]
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g⁻¹ Q).symm
  · rw [hconj, ← Subgroup.map_map, hI]
    exact (Ideal.inertia_smul g⁻¹ Q).symm

/-- **The decomposition group at `Q` is conjugate to the image of the local Galois group** under
Mathlib's `Field.absoluteGaloisGroup.map`: there is `a ∈ G_K` such that `D_Q` is the conjugate by
`a` of the image of `G_{K_v}`. -/
theorem exists_decompositionGroup_eq_map_conj_range_absoluteGaloisGroup_map
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ a : Field.absoluteGaloisGroup K, decompositionGroup K Q =
      (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →* _).range.map
          (MulAut.conj a).toMonoidHom := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q
  rw [← hv]
  obtain ⟨a, ha⟩ := exists_absoluteGaloisGroup_map_eq_conj (algebraMap K _)
    (toAlgebraicClosureAdicCompletion K e).toRingHom
    (fun c ↦ ((toAlgebraicClosureAdicCompletion K e).commutes c).trans
      (IsScalarTower.algebraMap_apply K _ _ c))
    (fun σ ↦ (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val)
    (toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e)
  -- `a` compares the embedding of `K^alg` that Mathlib chooses with the one that induces `Q`.
  have hcancel (x : Field.absoluteGaloisGroup K) : MulAut.conj a (a⁻¹ * x * a) = x := by
    simp [mul_assoc]
  have hconj σ := (congrArg (MulAut.conj a) (ha σ)).trans (hcancel _)
  refine ⟨a, SetLike.ext fun g ↦ ?_⟩
  rw [decompositionGroup_eq_decompositionSubgroup, ← he]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective ⟨g, hg⟩
    exact Subgroup.mem_map.2 ⟨_, ⟨σ, rfl⟩, (hconj σ).trans (congrArg Subtype.val hσ)⟩
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact (hconj σ).symm ▸ (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).property

end IsDedekindDomain.HeightOneSpectrum
