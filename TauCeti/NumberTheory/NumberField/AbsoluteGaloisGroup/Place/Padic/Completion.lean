/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.DenseSubfield
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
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

* `IsDedekindDomain.HeightOneSpectrum.decompositionMap_injective`: the decomposition maps are
  injective.
* `IsDedekindDomain.HeightOneSpectrum.exists_decompositionMap_eq_conj`: the decomposition maps along
  two embeddings are conjugate in `G_K`.
* `IsDedekindDomain.HeightOneSpectrum.exists_range_decompositionMap_eq`: for every prime `Q` over
  `v` there is an embedding `τ` whose decomposition map has image `D_Q`, maps inertia onto `I_Q` and
  matches the arithmetic Frobenius lifts with the arithmetic Frobenius elements at `Q`.
* `IsDedekindDomain.HeightOneSpectrum.exists_isMaximal_range_decompositionMap_eq`: for every
  embedding `τ` there is a maximal ideal `Q` over `v` with these properties.
* `IsDedekindDomain.HeightOneSpectrum.mem_frobeniusSet_singleton_iff_exists_decompositionMap`: the
  arithmetic Frobenius elements above `v` are the images of the arithmetic Frobenius lifts of `K_v`.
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

/-- The decomposition map at a finite place is injective. -/
theorem decompositionMap_injective : Function.Injective (v.decompositionMap τ) :=
  (absoluteGaloisGroupRestrictEquiv K).symm.injective.comp <|
    τ.absoluteGaloisGroupMap_injective_of_denseRange (v.denseRange_algebraMap K)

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

/-- At the place of an embedding `e : K^alg →+* PadicAlgCl p` that is the valuation subring at `Q`,
the isomorphism `G_{K_v} ≃ D_Q` matches the arithmetic Frobenius lifts of `K_v` with the arithmetic
Frobenius elements at `Q`. -/
private theorem isArithFrobeniusLift_iff_isArithFrobAtIntegralPrime {p : ℕ} [Fact p.Prime]
    (e : AlgebraicClosure K →+* PadicAlgCl p)
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime]
    (he : (integerValuationSubring p).comap e = Q.valuationSubringAtPrime (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup (((e.comp (algebraMap K _)).padicPrime p).adicCompletion K)) :
    IsArithFrobeniusLift _ σ ↔
      IsArithFrobAtIntegralPrime (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val Q := by
  -- `Q` lies over the place of `K` induced by `e`, because both are centres of the same subring.
  have hQ : Q.under (𝓞 K) = _ := Ideal.isCenteredAt_valuationSubringAtPrime.under.unique
    (he ▸ ValuationSubring.liesOver_comap_integerValuationSubring (K := K) p e rfl)
  refine .trans ?_ (isArithFrobAtIntegralPrime_iff_residue Q).symm
  rw [isArithFrobeniusLift_iff_residue_smul_eq_pow, ← he, hQ,
    natCard_residueField_adicCompletion_eq_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨fun h ↦ ⟨Subtype.property _, IsLocalRing.residue_surjective.forall.2 h⟩,
    fun ⟨_, h⟩ y ↦ h (IsLocalRing.residue _ y)⟩

/-- **Decomposition and inertia groups and Frobenius elements arise from the local Galois group.**
For a finite place `v` of a number field `K` and a prime `Q` of the integral closure of `𝓞 K` in
`K^alg` lying over `v`, there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures whose
decomposition map `G_{K_v} → G_K` has image `decompositionGroup K Q`, maps the inertia group of
`K_v` onto `inertiaGroup K Q`, and maps an element to an arithmetic Frobenius element at `Q` exactly
when it is an arithmetic Frobenius lift. -/
theorem exists_range_decompositionMap_eq
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
        Field.absoluteGaloisGroup K).range = decompositionGroup K Q ∧
      (separableClosureInertiaSubgroup (v.adicCompletion K)).map
        (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
          Field.absoluteGaloisGroup K) = inertiaGroup K Q ∧
      ∀ σ : Field.absoluteGaloisGroup (v.adicCompletion K), IsArithFrobAtIntegralPrime
        (v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv _ σ)) Q ↔
          IsArithFrobeniusLift _ σ := by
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
  refine ⟨SetLike.ext fun g ↦ ⟨?_, fun hg ↦ ?_⟩, SetLike.ext fun g ↦ ⟨?_, fun hg ↦ ?_⟩, fun σ ↦ ?_⟩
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
  · rw [hmap, isArithFrobeniusLift_iff_isArithFrobAtIntegralPrime e Q he]

/-- **Every embedding induces a prime.** For a finite place `v` of a number field `K` and any
embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures, there is a maximal ideal `Q` of the integral
closure of `𝓞 K` in `K^alg` over `v` such that the decomposition map `G_{K_v} → G_K` along `τ` has
image `decompositionGroup K Q`, maps the inertia group of `K_v` onto `inertiaGroup K Q`, and maps an
element to an arithmetic Frobenius element at `Q` exactly when it is an arithmetic Frobenius
lift. -/
theorem exists_isMaximal_range_decompositionMap_eq
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    ∃ Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K)), Q.IsMaximal ∧
      Q.under (𝓞 K) = v.asIdeal ∧
      (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
        Field.absoluteGaloisGroup K).range = decompositionGroup K Q ∧
      (separableClosureInertiaSubgroup (v.adicCompletion K)).map
        (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
          Field.absoluteGaloisGroup K) = inertiaGroup K Q ∧
      ∀ σ : Field.absoluteGaloisGroup (v.adicCompletion K), IsArithFrobAtIntegralPrime
        (v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv _ σ)) Q ↔
          IsArithFrobeniusLift _ σ := by
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 K) (AlgebraicClosure K)) v.asIdeal
  obtain ⟨τ₀, hD, hI, hF⟩ := v.exists_range_decompositionMap_eq Q
  -- `τ` differs from the embedding `τ₀` attached to `Q` by some `g ∈ G_K`, and induces `g⁻¹ • Q`.
  obtain ⟨g, hg⟩ := v.exists_decompositionMap_eq_conj τ₀ τ
  have hconj : (v.decompositionMap τ :
      AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K) =
      (MulAut.conj g⁻¹).toMonoidHom.comp (v.decompositionMap τ₀ :
        AbsoluteGaloisGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K) :=
    MonoidHom.ext fun σ ↦ by simp [hg]
  refine ⟨g⁻¹ • Q, inferInstance, ?_, ?_, ?_, fun σ ↦ ?_⟩
  · rw [Ideal.under_smul, ← Ideal.over_def Q v.asIdeal]
  · rw [hconj, MonoidHom.range_comp, hD]
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g⁻¹ Q).symm
  · rw [hconj, ← Subgroup.map_map, hI]
    exact (Ideal.inertia_smul g⁻¹ Q).symm
  · rw [← hF, hg]
    exact ⟨fun h ↦ by simpa [mul_assoc] using h.conj g, fun h ↦ by simpa using h.conj g⁻¹⟩

/-- **Arithmetic Frobenius lifts of `K_v` map to arithmetic Frobenius elements above `v`** under the
decomposition map along any embedding. -/
theorem decompositionMap_mem_frobeniusSet_singleton
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion K)} (hσ : IsArithFrobeniusLift _ σ) :
    v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv _ σ) ∈ frobeniusSet {v} := by
  obtain ⟨Q, hQ, hQv, -, -, hF⟩ := v.exists_isMaximal_range_decompositionMap_eq τ
  exact mem_frobeniusSet.2 ⟨v, rfl, Q, hQ, hQv, (hF σ).2 hσ⟩

/-- **The arithmetic Frobenius elements above `v` are those of `K_v`**: they are the images of the
arithmetic Frobenius lifts of `K_v` under the decomposition maps along all embeddings. -/
theorem mem_frobeniusSet_singleton_iff_exists_decompositionMap {g : Field.absoluteGaloisGroup K} :
    g ∈ frobeniusSet {v} ↔ ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∃ σ : Field.absoluteGaloisGroup (v.adicCompletion K), IsArithFrobeniusLift _ σ ∧
        v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv _ σ) = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨τ, σ, hσ, h⟩ ↦ h ▸ v.decompositionMap_mem_frobeniusSet_singleton τ hσ⟩
  obtain ⟨w, hw, Q, _, hQ, hg⟩ := mem_frobeniusSet.1 hg
  have : Q.LiesOver v.asIdeal := ⟨(hQ.trans (congrArg asIdeal hw)).symm⟩
  obtain ⟨τ, hD, -, hF⟩ := v.exists_range_decompositionMap_eq Q
  obtain ⟨σ, rfl⟩ := hD.ge hg.mem_stabilizer
  obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv _).surjective σ
  exact ⟨τ, σ, (hF σ).1 hg, rfl⟩

/-- **The decomposition group at `Q` is conjugate to the image of the local Galois group** under
Mathlib's `Field.absoluteGaloisGroup.map`: there is `a ∈ G_K` such that `D_Q` is the conjugate by
`a` of the image of `G_{K_v}`. -/
theorem exists_decompositionGroup_eq_map_conj_range_absoluteGaloisGroup_map
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ a : Field.absoluteGaloisGroup K, decompositionGroup K Q =
      (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →* _).range.map
          (MulAut.conj a).toMonoidHom := by
  obtain ⟨τ, hD, -⟩ := v.exists_range_decompositionMap_eq Q
  obtain ⟨φ, a, hφ, ha⟩ := exists_conj_absoluteGaloisGroupMap τ
  -- `φ` is the decomposition map along `τ`, and `a` compares it with Mathlib's map.
  have hmap (σ : Field.absoluteGaloisGroup (v.adicCompletion K)) :
      MulAut.conj a (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) σ) =
        v.decompositionMap τ (absoluteGaloisGroupRestrictEquiv _ σ) := by
    rw [ha, ← (absoluteGaloisGroupRestrictEquiv K).injective ((hφ σ).trans
      (v.absoluteGaloisGroupRestrictEquiv_decompositionMap τ _).symm)]
    simp [mul_assoc]
  refine ⟨a, hD.symm.trans (SetLike.ext fun g ↦ ⟨?_, ?_⟩)⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv _).surjective σ
    exact Subgroup.mem_map.2 ⟨_, ⟨σ, rfl⟩, hmap σ⟩
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨_, (hmap σ).symm⟩

end IsDedekindDomain.HeightOneSpectrum
