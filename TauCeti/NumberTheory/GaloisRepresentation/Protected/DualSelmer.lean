/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected.Duality
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Cohomology
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension

/-!
# The dual Selmer group with a protected place

Let `F` be a number field containing a primitive `p`-th root of unity `ζ`, let `k` be a field of
characteristic `p`, let `ρbar : G_F →* GL₂(k)` be a residual representation, and let `M` be a finite
discrete `G_F`-module identified with `ad⁰ ρbar` by `ψ`. As `μ_p ⊂ F`, the trace form identifies `M`
with its Tate dual `M(1) = Hom(M, μ_p)` (`TauCeti.adZeroKummerDual`).

Let `v` be a finite place of `F` and `j : Fˢ →ₐ[F] F_vˢ` an embedding, giving a decomposition map
`G_{F_v} → G_F` (`IsDedekindDomain.HeightOneSpectrum.decompositionMap`). A class of `H¹(G_F, M)`
satisfies the dual unipotent-inertia condition `L_v^⊥` along `j` when its localization in
`H¹(F_v, Hom(M, μ_p))` pairs to zero with the tangent space `L_v` of the unipotent-inertia
condition; these classes form `TauCeti.GaloisRep.globalUnipotentInertiaDualH1`.

For sets `T`, `P`, `Q` of finite places, `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1` is the
dual Selmer group

```text
H_Q = ker (H¹(G_{F,T ∪ P ∪ Q}, M(1)) → ⊕_{v ∈ P} H¹(F_v, M(1)) / L_v^⊥ ⊕ ⊕_{w ∈ Q} H¹(F_w, M(1)))
```

of the Taylor–Wiles method with framed places `T` and the unipotent-inertia condition at `P`,
realized as a `k`-subspace of `H¹(G_F, M)`.

At a place `v ∈ P` prime to `p` where `ρbar` is protected, the dual condition is vanishing on
inertia above `v`. When this holds at every place of `P`, and `P` is disjoint from `T`, `H_Q` is the
group of the classes unramified outside `T ∪ Q` and locally trivial at `Q`
(`TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_inf`), and `H_∅` is the group of the classes
unramified outside `T`.

## Main definitions

* `TauCeti.GaloisRep.localRestriction`: the restriction of a homomorphism from `G_F` to `G_{F_v}`
  along `j`.
* `TauCeti.GaloisRep.localAction`: the action of `G_{F_v}` on a `G_F`-module along `j`.
* `TauCeti.GaloisRep.kummerDualLocalization`: the localization `H¹(G_F, M) → H¹(F_v, Hom(M, μ_p))`
  along `j`, through the trace-form duality.
* `TauCeti.GaloisRep.globalUnipotentInertiaDualH1`: the subspace of the global classes that satisfy
  `L_v^⊥` along `j`.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1`: the dual Selmer group `H_Q`.

## Main results

* `TauCeti.GaloisRep.isProtectedAt_localRestriction_iff_map`: protection of the restriction is
  protection at the image of the inertia group of `F_v`.
* `TauCeti.GaloisRep.isProtectedAt_localRestriction_iff`: protection at `v` may be tested on the
  restriction to `G_{F_v}` or at the inertia group of a prime of `F^alg` above `v`.
* `TauCeti.GaloisRep.kummerDualLocalization_smul`: localization in `H¹(F_v, Hom(M, μ_p))`
  carries scalars of `k` to their transposes.
* `TauCeti.GaloisRep.mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero`: at a protected
  place prime to `p`, the dual condition is vanishing on the image of inertia.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_empty_inf_locallyTrivialH1`: `H_Q` is the group
  of the classes of `H_∅` that are locally trivial at `Q`.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_inf`: `H_Q` through inertia and decomposition
  groups.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*, GitHub
  release v1.0.0 (2026), Lemma 3.4 and its proof.
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.ContCohomology
open scoped ValuativeRel

namespace TauCeti.GaloisRep

section LocalRestriction

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))

/-- **The restriction to a decomposition group.** The restriction of a homomorphism `ρ` from `G_F`
to the absolute Galois group of `F_v`, along the decomposition map attached to
`j : Fˢ →ₐ[F] F_vˢ`. -/
noncomputable def localRestriction {H : Type*} [Monoid H]
    (ρ : Field.absoluteGaloisGroup F →* H) : Field.absoluteGaloisGroup (v.adicCompletion F) →* H :=
  ρ.comp ((v.decompositionMap j : AbsoluteGaloisGroup (v.adicCompletion F) →*
    Field.absoluteGaloisGroup F).comp (absoluteGaloisGroupRestrictEquiv _).toMonoidHom)

@[simp]
theorem localRestriction_apply {H : Type*} [Monoid H] (ρ : Field.absoluteGaloisGroup F →* H)
    (σ : Field.absoluteGaloisGroup (v.adicCompletion F)) :
    localRestriction v j ρ σ =
      ρ (v.decompositionMap j (absoluteGaloisGroupRestrictEquiv (v.adicCompletion F) σ)) :=
  (rfl)

/-- The restriction to `G_{F_v}` of a locally constant homomorphism is locally constant. -/
theorem isLocallyConstant_localRestriction {H : Type*} [Monoid H]
    {ρ : Field.absoluteGaloisGroup F →* H} (hρ : IsLocallyConstant ρ) :
    IsLocallyConstant (localRestriction v j ρ) := by
  rw [localRestriction, MonoidHom.coe_comp]
  exact hρ.comp_continuous ((v.decompositionMap j).continuous.comp
    (absoluteGaloisGroupRestrictEquiv (v.adicCompletion F)).continuous)

/-- The restriction of `ρ` to `G_{F_v}` along `j` is protected at inertia exactly when `ρ` is
protected at the image of the inertia group of `F_v` under the decomposition map. -/
theorem isProtectedAt_localRestriction_iff_map {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {ρ : Field.absoluteGaloisGroup F →* GL n R} :
    (localRestriction v j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      ρ.IsProtectedAt ((separableClosureInertiaSubgroup (v.adicCompletion F)).map
        (v.decompositionMap j : AbsoluteGaloisGroup (v.adicCompletion F) →*
          Field.absoluteGaloisGroup F)) := by
  rw [localRestriction, MonoidHom.isProtectedAt_comp_iff, ← Subgroup.map_map,
    ← separableClosureInertiaSubgroup_def]

/-- **Protection at a place.** For every embedding `j : Fˢ →ₐ[F] F_vˢ` and every prime `Q` of the
integral closure of `𝓞 F` in `F^alg` over `v`, the restriction of `ρ` to `G_{F_v}` along `j` is
protected at inertia exactly when `ρ` is protected at `inertiaGroup F Q`. -/
theorem isProtectedAt_localRestriction_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {ρ : Field.absoluteGaloisGroup F →* GL n R}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    (hQ : Q.under (𝓞 F) = v.asIdeal) :
    (localRestriction v j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      ρ.IsProtectedAt (inertiaGroup F Q) := by
  obtain ⟨Q', _, hQ', -, hI⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q' Q (hQ'.trans hQ.symm)
  -- The inertia groups at `Q'` and `Q` are conjugate, and protection does not depend on the basis.
  have hconj : ρ.comp (MulAut.conj σ : Field.absoluteGaloisGroup F →* Field.absoluteGaloisGroup F) =
      (MulAut.conj (ρ σ) : GL n R →* GL n R).comp ρ := by ext1; simp
  rw [isProtectedAt_localRestriction_iff_map, hI, hσ, ← MonoidHom.isProtectedAt_comp_iff, hconj,
    MonoidHom.isProtectedAt_conj_iff]

/-- Protection of the restriction of `ρ` to `G_{F_v}` does not depend on the embedding
`j : Fˢ →ₐ[F] F_vˢ`. -/
theorem isProtectedAt_localRestriction_iff_of_embedding {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {ρ : Field.absoluteGaloisGroup F →* GL n R}
    (j' : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    (localRestriction v j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      (localRestriction v j' ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) := by
  obtain ⟨Q, _, hQ, -⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  rw [isProtectedAt_localRestriction_iff v j hQ, isProtectedAt_localRestriction_iff v j' hQ]

end LocalRestriction

variable {F : Type} [Field F] [NumberField F] {k : Type*} [Field k]
  {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k)}

section Condition

variable (v : HeightOneSpectrum (𝓞 F))
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))

variable (M) in
/-- The action of `G_{F_v}` on a `G_F`-module through the decomposition map along `j`. -/
@[instance_reducible]
noncomputable def localAction : DistribMulAction (AbsoluteGaloisGroup (v.adicCompletion F)) M :=
  DistribMulAction.compHom M (v.decompositionMap j :
    AbsoluteGaloisGroup (v.adicCompletion F) →* Field.absoluteGaloisGroup F)

/-- An element of `G_{F_v}` acts through its image under the decomposition map. -/
@[simp]
theorem localAction_smul_def (σ : AbsoluteGaloisGroup (v.adicCompletion F)) (m : M) :
    letI := localAction M v j
    σ • m = v.decompositionMap j σ • m :=
  (rfl)

variable (M) in
/-- The action `localAction` is continuous. -/
theorem continuousSMul_localAction [TopologicalSpace M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M] :
    letI := localAction M v j
    ContinuousSMul (AbsoluteGaloisGroup (v.adicCompletion F)) M :=
  MulAction.continuousSMul_compHom (v.decompositionMap j).continuous

variable (k M) in
/-- The scalars of `k` commute with the action `localAction`. -/
theorem smulCommClass_localAction [SMulCommClass (Field.absoluteGaloisGroup F) k M] :
    letI := localAction M v j
    SMulCommClass k (AbsoluteGaloisGroup (v.adicCompletion F)) M :=
  letI := localAction M v j
  ⟨fun a σ m ↦ by
    rw [localAction_smul_def, localAction_smul_def, smul_comm (v.decompositionMap j σ)]⟩

/-- An identification of `M` with `ad⁰ ρbar` is equivariant for the action `localAction` of
`G_{F_v}` as well. -/
theorem apply_localAction_smul
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) =
      adZeroRepresentation ρbar g (ψ m))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion F)) (m : M) :
    letI := localAction M v j
    ψ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion F) σ • m) =
      adZeroRepresentation (localRestriction v j ρbar) σ (ψ m) := by
  rw [localAction_smul_def, hψ]
  ext1
  simp

variable [TopologicalSpace M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [DiscreteTopology M] [Finite M]
  [ContinuousConstSMul k M] {p : ℕ} [NeZero p] [Algebra (ZMod p) k]
  (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
  {ζ : F} (hζ : IsPrimitiveRoot ζ p)

omit [SMulCommClass (Field.absoluteGaloisGroup F) k M] [ContinuousConstSMul k M] in
/-- **Localization through the trace-form duality.** The localization
`H¹(G_F, M) → H¹(F_v, Hom(M, μ_p))` along the decomposition map attached to `j` and the trace-form
duality `M ≅ Hom(M, μ_p)`, for `M ≅ ad⁰ ρbar` and `μ_p ⊂ F`. -/
noncomputable def kummerDualLocalization :
    letI := localAction M v j
    haveI := continuousSMul_localAction M v j
    H1 (Field.absoluteGaloisGroup F) M →+ H1 (AbsoluteGaloisGroup (v.adicCompletion F))
      (InternalHom (AbsoluteGaloisGroup (v.adicCompletion F)) M
        (KummerCoeff (v.adicCompletion F) p)) :=
  letI := localAction M v j
  haveI := continuousSMul_localAction M v j
  explicitMap1 _ _ _ _ (v.decompositionMap j)
    (adZeroKummerDual (ψ := ψ.toAddEquiv) (apply_localAction_smul v j hψ)
      (hζ.map_of_injective (algebraMap F (v.adicCompletion F)).injective))
    continuous_of_discreteTopology fun σ m ↦ by
      simp only [← localAction_smul_def, DistribMulActionHom.coe_fn_coe, map_smul]

omit [SMulCommClass (Field.absoluteGaloisGroup F) k M] [ContinuousConstSMul k M] in
/-- The localization `kummerDualLocalization` is the map induced on `H¹` by the decomposition map
and the trace-form duality `adZeroKummerDual`. -/
theorem kummerDualLocalization_apply (x : H1 (Field.absoluteGaloisGroup F) M) :
    letI := localAction M v j
    haveI := continuousSMul_localAction M v j
    kummerDualLocalization v j hψ hζ x =
      explicitMap1 _ _ _ _ (v.decompositionMap j)
        (adZeroKummerDual (ψ := ψ.toAddEquiv) (apply_localAction_smul v j hψ)
          (hζ.map_of_injective (algebraMap F (v.adicCompletion F)).injective))
        continuous_of_discreteTopology (fun σ m ↦ by
          simp only [← localAction_smul_def, DistribMulActionHom.coe_fn_coe, map_smul]) x :=
  (rfl)

/-- **Localization and scalars.** The localization `H¹(G_F, M) → H¹(F_v, Hom(M, μ_p))` carries
multiplication by `a : k` to the map induced by precomposition with `a`. -/
@[simp]
theorem kummerDualLocalization_smul (a : k) (x : H1 (Field.absoluteGaloisGroup F) M) :
    letI := localAction M v j
    haveI := continuousSMul_localAction M v j
    haveI := smulCommClass_localAction k M v j
    kummerDualLocalization v j hψ hζ (a • x) =
      explicitCoeff1 (AbsoluteGaloisGroup (v.adicCompletion F)) _
        (InternalHom.precomp _
          (SMulCommClass.toDistribMulActionHom (AbsoluteGaloisGroup (v.adicCompletion F)) M a))
        continuous_of_discreteTopology (kummerDualLocalization v j hψ hζ x) := by
  let := localAction M v j
  have := continuousSMul_localAction M v j
  have := smulCommClass_localAction k M v j
  rw [kummerDualLocalization_apply, kummerDualLocalization_apply]
  exact explicitMap1_smul_eq_explicitCoeff1 _ _ _ _ _ (fun m ↦ adZeroKummerDual_smul _ _ a m) x

/-- **The dual unipotent-inertia condition on global classes.** The classes of `H¹(G_F, M)`, for
`M ≅ ad⁰ ρbar` and `μ_p ⊂ F`, whose localization in `H¹(F_v, Hom(M, μ_p))` along `j`
(`kummerDualLocalization`) lies in the annihilator `L_v^⊥` of the unipotent-inertia tangent space
(`TauCeti.unipotentInertiaDualH1`). -/
noncomputable def globalUnipotentInertiaDualH1 : Submodule k (H1 (Field.absoluteGaloisGroup F) M) :=
  letI := localAction M v j
  haveI := continuousSMul_localAction M v j
  { (unipotentInertiaDualH1 p (localRestriction v j ρbar) ψ.toAddEquiv).comap
      (kummerDualLocalization v j hψ hζ) with
    smul_mem' a x hx := by
      have := smulCommClass_localAction k M v j
      refine AddSubgroup.mem_comap.2 ?_
      rw [kummerDualLocalization_smul]
      exact explicitCoeff1_precomp_mem_unipotentInertiaDualH1 _ (map_smul ψ a)
        (AddSubgroup.mem_comap.1 hx) }

variable {x : H1 (Field.absoluteGaloisGroup F) M}

/-- A global class satisfies the dual condition along `j` exactly when its localization lies in
`L_v^⊥`. -/
@[simp]
theorem mem_globalUnipotentInertiaDualH1_iff :
    letI := localAction M v j
    haveI := continuousSMul_localAction M v j
    x ∈ globalUnipotentInertiaDualH1 v j hψ hζ ↔
      kummerDualLocalization v j hψ hζ x ∈
        unipotentInertiaDualH1 p (localRestriction v j ρbar) ψ.toAddEquiv :=
  AddSubgroup.mem_comap

/-- **The dual condition at a protected place is vanishing on inertia.** Let `ρbar` have open kernel
over a field `k` of characteristic `p` with `2 ≠ 0`. If `v` does not divide `p` and the
restriction of `ρbar` to `G_{F_v}` along `j` is protected, then a class of `H¹(G_F, M)` satisfies
`L_v^⊥` along `j` exactly when it vanishes on the image of the inertia group of `F_v`. -/
theorem mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero [Fact p.Prime]
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F))) (h2 : (2 : k) ≠ 0)
    (hv : (p : 𝓞 F) ∉ v.asIdeal)
    (hprot : (localRestriction v j ρbar).IsProtectedAt (inertiaSubgroup (v.adicCompletion F))) :
    x ∈ globalUnipotentInertiaDualH1 v j hψ hζ ↔
      explicitRes1 (Field.absoluteGaloisGroup F) M
        ((separableClosureInertiaSubgroup (v.adicCompletion F)).map (v.decompositionMap j :
          AbsoluteGaloisGroup (v.adicCompletion F) →* Field.absoluteGaloisGroup F)) x = 0 := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  -- `k` embeds in the finite module `M ≅ ad⁰ ρbar`.
  have : Finite k := Finite.of_injective (fun a ↦ ψ.symm ⟨Matrix.single 0 1 a, by simp⟩)
    fun a b h ↦ by simpa using congrArg (fun m ↦ (ψ m : Matrix (Fin 2) (Fin 2) k) 0 1) h
  let := localAction M v j
  have := continuousSMul_localAction M v j
  let := v.finitePadicExtension
  have hp : p.Coprime (ringChar 𝓀[v.adicCompletion F]) :=
    ((CharP.prime_ringChar 𝓀[v.adicCompletion F]).coprime_iff_not_dvd.2
      (mt v.ringChar_residueField_adicCompletion_dvd_iff.1 hv)).symm
  have hc := isLocallyConstant_localRestriction v j (ρbar.isLocallyConstant_of_isOpen_ker hρ)
  rw [mem_globalUnipotentInertiaDualH1_iff, hprot.unipotentInertiaDualH1_eq_unramifiedH1 hc hp h2
    (apply_localAction_smul v j hψ) (Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ)) : ℕ),
    kummerDualLocalization_apply]
  exact (v.decompositionMap j).explicitMap1_mem_unramifiedH1_iff
    (adZeroKummerDual_bijective _ _ (by simpa using h2)) _ _

end Condition

section Selmer

variable [TopologicalSpace M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [DiscreteTopology M] [Finite M]
  [ContinuousConstSMul k M] {p : ℕ} [NeZero p] [Algebra (ZMod p) k]
  (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
  {ζ : F} (hζ : IsPrimitiveRoot ζ p) (T P Q : Set (HeightOneSpectrum (𝓞 F)))

/-- **The dual Selmer group `H_Q` with unipotent-inertia conditions at `P`.** For `M ≅ ad⁰ ρbar` and
`μ_p ⊂ F`, the classes of `H¹(G_F, M)` that are unramified outside `T ∪ P ∪ Q`, satisfy the dual
condition `L_v^⊥` at every `v ∈ P` (along every embedding `Fˢ →ₐ[F] F_vˢ`), and are locally trivial
at every place of `Q`. No condition is imposed at the places of `T` outside `P` and `Q`. -/
noncomputable def unipotentInertiaDualSelmerH1 :
    Submodule k (H1 (Field.absoluteGaloisGroup F) M) :=
  unramifiedOutsideH1 F k M (T ∪ P ∪ Q) ⊓
    (⨅ (v ∈ P) (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      globalUnipotentInertiaDualH1 v j hψ hζ) ⊓ locallyTrivialH1 F k M Q

variable {T P Q}

/-- The defining conditions of the dual Selmer group `H_Q`. -/
@[simp]
theorem mem_unipotentInertiaDualSelmerH1_iff {x : H1 (Field.absoluteGaloisGroup F) M} :
    x ∈ unipotentInertiaDualSelmerH1 hψ hζ T P Q ↔
      x ∈ unramifiedOutsideH1 F k M (T ∪ P ∪ Q) ∧
        (∀ v ∈ P, ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
          x ∈ globalUnipotentInertiaDualH1 v j hψ hζ) ∧ x ∈ locallyTrivialH1 F k M Q := by
  simp only [unipotentInertiaDualSelmerH1, Submodule.mem_inf, Submodule.mem_iInf, and_assoc]

/-- **Auxiliary places impose local triviality only**: `H_Q` is the group of the classes of `H_∅`
that are locally trivial at `Q`, since locally trivial classes are unramified. -/
theorem unipotentInertiaDualSelmerH1_eq_empty_inf_locallyTrivialH1 :
    unipotentInertiaDualSelmerH1 hψ hζ T P Q =
      unipotentInertiaDualSelmerH1 hψ hζ T P ∅ ⊓ locallyTrivialH1 F k M Q := by
  ext x
  rw [Submodule.mem_inf, mem_unipotentInertiaDualSelmerH1_iff, mem_unipotentInertiaDualSelmerH1_iff,
    Set.union_empty, locallyTrivialH1_empty]
  exact ⟨fun ⟨hur, hL, hQ⟩ ↦ ⟨⟨unramifiedOutsideH1_union_inf_locallyTrivialH1_le _ Q ⟨hur, hQ⟩, hL,
    Submodule.mem_top⟩, hQ⟩,
    fun ⟨⟨hur, hL, _⟩, hQ⟩ ↦ ⟨unramifiedOutsideH1_mono Set.subset_union_left hur, hL, hQ⟩⟩

/-- **The dual Selmer group through inertia and decomposition groups.** Let `ρbar` have open kernel
over a field of characteristic `p` with `2 ≠ 0`, and let `P` consist of places prime to `p`
at which `ρbar` is protected. Then `H_Q` is the group of the classes that are unramified outside
`(T \ P) ∪ Q` and locally trivial at `Q`. In particular, when `T` and `P` are disjoint, `H_∅` is
the group of the classes unramified outside `T`. -/
theorem unipotentInertiaDualSelmerH1_eq_inf [Fact p.Prime]
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F))) (h2 : (2 : k) ≠ 0)
    (hP : ∀ v ∈ P, (p : 𝓞 F) ∉ v.asIdeal)
    (hprot : ∀ v ∈ P, ∃ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
      (localRestriction v j ρbar).IsProtectedAt (inertiaSubgroup (v.adicCompletion F))) :
    unipotentInertiaDualSelmerH1 hψ hζ T P Q =
      unramifiedOutsideH1 F k M (T \ P ∪ Q) ⊓ locallyTrivialH1 F k M Q := by
  ext x
  have hdual (v) (hv : v ∈ P) (j) :=
    mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero v j hψ hζ (x := x) hρ h2 (hP v hv)
      ((hprot v hv).elim fun j' hj' ↦
        (isProtectedAt_localRestriction_iff_of_embedding v j j').2 hj')
  rw [mem_unipotentInertiaDualSelmerH1_iff, Submodule.mem_inf, ← and_assoc]
  refine and_congr_left fun hQ ↦ ⟨fun ⟨hur, hL⟩ ↦ ?_, fun hur ↦ ⟨?_, fun v hv j ↦ ?_⟩⟩
  · rw [mem_unramifiedOutsideH1_iff_forall_decompositionMap] at hur ⊢
    intro v hv j
    by_cases hvP : v ∈ P
    · exact (hdual v hvP j).1 (hL v hvP j)
    · refine hur v ?_ j
      simp only [Set.mem_union, Set.mem_sdiff] at hv ⊢
      tauto
  · exact unramifiedOutsideH1_mono (Set.union_subset_union_left _
      (Set.sdiff_subset.trans Set.subset_union_left)) hur
  · -- Classes locally trivial at `Q` are unramified there, so `x` is unramified outside `T \ P`.
    exact (hdual v hv j).2 (mem_unramifiedOutsideH1_iff_forall_decompositionMap.1
      (unramifiedOutsideH1_union_inf_locallyTrivialH1_le (T \ P) Q ⟨hur, hQ⟩) v (by simp [hv]) j)

end Selmer

end TauCeti.GaloisRep
