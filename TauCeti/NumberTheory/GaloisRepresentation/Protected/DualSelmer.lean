/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected.Duality
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
import TauCeti.NumberTheory.GaloisRepresentation.Protected.Restriction
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Cohomology
import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic

/-!
# The dual Selmer group with a protected place

Let `F` be a number field containing a primitive `p`-th root of unity `ζ`, let `k` be a commutative
`ℤ/p`-algebra, let `ρbar : G_F →* GL₂(k)` be a homomorphism, and let `M` be a finite discrete
`G_F`-module identified with `ad⁰ ρbar` by `ψ`. As `μ_p ⊂ F`, the trace form gives an equivariant
map from `M` to its Tate dual `M(1) = Hom(M, μ_p)` (`TauCeti.adZeroKummerDual`). In the results on
protected places `k` is a field of characteristic `p ≠ 2`, and this map is an isomorphism.

Let `v` be a finite place of `F` and `j : Fˢ →ₐ[F] F_vˢ` an embedding, giving a decomposition map
`G_{F_v} → G_F` (`IsDedekindDomain.HeightOneSpectrum.decompositionMap`), along which homomorphisms
from `G_F` restrict (`IsDedekindDomain.HeightOneSpectrum.localRestriction`) and `G_F`-modules become
`G_{F_v}`-modules (`IsDedekindDomain.HeightOneSpectrum.localAction`). A class of `H¹(G_F, M)`
satisfies the dual unipotent-inertia condition `L_v^⊥` along `j` when its localization in
`H¹(F_v, Hom(M, μ_p))` pairs to zero with the tangent space `L_v` of the unipotent-inertia
condition; these classes form `IsDedekindDomain.HeightOneSpectrum.globalUnipotentInertiaDualH1`.

For sets `T`, `P`, `Q` of finite places, `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1` is the
`k`-subspace `H_Q` of `H¹(G_F, M)` of the classes that are unramified outside `T ∪ P ∪ Q`, satisfy
`L_v^⊥` at the places of `P` and are locally trivial at `Q`. When `ad⁰ ρbar` is unramified outside
`T ∪ P ∪ Q` and the trace form is perfect, this is the dual Selmer group

```text
H_Q = ker (H¹(G_{F,T ∪ P ∪ Q}, M(1)) → ⊕_{v ∈ P} H¹(F_v, M(1)) / L_v^⊥ ⊕ ⊕_{w ∈ Q} H¹(F_w, M(1)))
```

of the Taylor–Wiles method with framed places `T` and the unipotent-inertia condition at `P`.

At a place `v ∈ P` prime to `p` where `ρbar` is protected, the dual condition is vanishing on
inertia above `v`. When this holds at every place of `P`, and `P` is disjoint from `T`, `H_Q` is the
group of the classes unramified outside `T ∪ Q` and locally trivial at `Q`
(`TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_unramifiedOutsideH1_inf_locallyTrivialH1`), and
`H_∅` is the group of the classes unramified outside `T`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.kummerDualLocalization`: the localization
  `H¹(G_F, M) → H¹(F_v, Hom(M, μ_p))` along `j`, through the trace-form duality.
* `IsDedekindDomain.HeightOneSpectrum.globalUnipotentInertiaDualH1`: the subspace of the global
  classes that satisfy `L_v^⊥` along `j`.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1`: the dual Selmer group `H_Q`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.kummerDualLocalization_smul`: localization in
  `H¹(F_v, Hom(M, μ_p))` carries scalars of `k` to their transposes.
* `IsDedekindDomain.HeightOneSpectrum.globalUnipotentInertiaDualH1_eq_of_embedding`: the dual
  condition does not depend on `j`.
* `IsDedekindDomain.HeightOneSpectrum.mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero`: at
  a protected place prime to `p`, the dual condition is vanishing on the image of inertia.
* `TauCeti.GaloisRep.mem_unipotentInertiaDualSelmerH1_iff_of_embedding`: membership in `H_Q`, with
  the dual condition tested along one embedding at each place of `P`.
* `TauCeti.GaloisRep.finite_unipotentInertiaDualSelmerH1`: `H_Q` is finite for finite `T` and `P`.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_empty_inf_locallyTrivialH1`: `H_Q` is the group
  of the classes of `H_∅` that are locally trivial at `Q`.
* `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_unramifiedOutsideH1_inf_locallyTrivialH1`:
  `H_Q` through inertia and decomposition groups.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*, GitHub
  release v1.0.0 (2026), Lemma 3.4 and its proof.
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti TauCeti.ContCohomology TauCeti.GaloisRep
open scoped ValuativeRel

variable {F : Type} [Field F] [NumberField F]

namespace IsDedekindDomain.HeightOneSpectrum

section Condition

variable {k : Type*} [CommRing k] {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (v : HeightOneSpectrum (𝓞 F))
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))

/-- An identification of `M` with `ad⁰ ρbar` is equivariant for the action `localAction` of
`G_{F_v}` as well. -/
theorem apply_localAction_smul_eq_adZeroRepresentation_localRestriction
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) =
      adZeroRepresentation ρbar g (ψ m))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion F)) (m : M) :
    letI := v.localAction j M
    ψ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion F) σ • m) =
      adZeroRepresentation (v.localRestriction j ρbar) σ (ψ m) := by
  rw [v.localAction_smul_def, hψ]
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
duality `M → Hom(M, μ_p)`, for `M ≅ ad⁰ ρbar` and `μ_p ⊂ F`. -/
noncomputable def kummerDualLocalization :
    letI := v.localAction j M
    haveI := v.continuousSMul_localAction j M
    H1 (Field.absoluteGaloisGroup F) M →+ H1 (AbsoluteGaloisGroup (v.adicCompletion F))
      (InternalHom (AbsoluteGaloisGroup (v.adicCompletion F)) M
        (KummerCoeff (v.adicCompletion F) p)) :=
  letI := v.localAction j M
  haveI := v.continuousSMul_localAction j M
  explicitMap1 _ _ _ _ (v.decompositionMap j)
    (adZeroKummerDual (ψ := ψ.toAddEquiv)
      (v.apply_localAction_smul_eq_adZeroRepresentation_localRestriction j hψ)
      (hζ.map_of_injective (algebraMap F (v.adicCompletion F)).injective))
    continuous_of_discreteTopology fun σ m ↦ by
      simp only [← v.localAction_smul_def, DistribMulActionHom.coe_fn_coe, map_smul]

omit [SMulCommClass (Field.absoluteGaloisGroup F) k M] [ContinuousConstSMul k M] in
/-- The localization `kummerDualLocalization` is the map induced on `H¹` by the decomposition map
and the trace-form duality `adZeroKummerDual`. -/
theorem kummerDualLocalization_apply (x : H1 (Field.absoluteGaloisGroup F) M) :
    letI := v.localAction j M
    haveI := v.continuousSMul_localAction j M
    v.kummerDualLocalization j hψ hζ x =
      explicitMap1 _ _ _ _ (v.decompositionMap j)
        (adZeroKummerDual (ψ := ψ.toAddEquiv)
          (v.apply_localAction_smul_eq_adZeroRepresentation_localRestriction j hψ)
          (hζ.map_of_injective (algebraMap F (v.adicCompletion F)).injective))
        continuous_of_discreteTopology (fun σ m ↦ by
          simp only [← v.localAction_smul_def, DistribMulActionHom.coe_fn_coe, map_smul]) x :=
  (rfl)

/-- **Localization and scalars.** The localization `H¹(G_F, M) → H¹(F_v, Hom(M, μ_p))` carries
multiplication by `a : k` to the map induced by precomposition with `a`. -/
@[simp]
theorem kummerDualLocalization_smul (a : k) (x : H1 (Field.absoluteGaloisGroup F) M) :
    letI := v.localAction j M
    haveI := v.continuousSMul_localAction j M
    haveI := v.smulCommClass_localAction j M k
    v.kummerDualLocalization j hψ hζ (a • x) =
      explicitCoeff1 (AbsoluteGaloisGroup (v.adicCompletion F)) _
        (InternalHom.precomp _
          (SMulCommClass.toDistribMulActionHom (AbsoluteGaloisGroup (v.adicCompletion F)) M a))
        continuous_of_discreteTopology (v.kummerDualLocalization j hψ hζ x) := by
  let := v.localAction j M
  have := v.continuousSMul_localAction j M
  have := v.smulCommClass_localAction j M k
  rw [kummerDualLocalization_apply, kummerDualLocalization_apply]
  exact explicitMap1_smul_eq_explicitCoeff1 _ _ _ _ _ (fun m ↦ adZeroKummerDual_smul _ _ a m) x

/-- **The dual unipotent-inertia condition on global classes.** The classes of `H¹(G_F, M)`, for
`M ≅ ad⁰ ρbar` and `μ_p ⊂ F`, whose localization in `H¹(F_v, Hom(M, μ_p))` along `j`
(`kummerDualLocalization`) lies in the annihilator `L_v^⊥` of the unipotent-inertia tangent space
(`TauCeti.unipotentInertiaDualH1`). -/
noncomputable def globalUnipotentInertiaDualH1 : Submodule k (H1 (Field.absoluteGaloisGroup F) M) :=
  letI := v.localAction j M
  haveI := v.continuousSMul_localAction j M
  { (unipotentInertiaDualH1 p (v.localRestriction j ρbar) ψ.toAddEquiv).comap
      (v.kummerDualLocalization j hψ hζ) with
    smul_mem' a x hx := by
      have := v.smulCommClass_localAction j M k
      refine AddSubgroup.mem_comap.2 ?_
      rw [kummerDualLocalization_smul]
      -- Scaling a cocycle by `a` preserves the condition on its first-order lift.
      refine explicitCoeff1_precomp_mem_unipotentInertiaDualH1 _ (fun σ _ m hm ↦ ?_)
        (AddSubgroup.mem_comap.1 hx)
      have hsmul : (ψ.toAddEquiv (a • m) : Matrix (Fin 2) (Fin 2) k) = a • ψ.toAddEquiv m := by
        simp
      rw [SMulCommClass.toDistribMulActionHom_toFun, hsmul, charpoly_firstOrderMatrix_smul, hm]
      simp }

variable {x : H1 (Field.absoluteGaloisGroup F) M}

/-- A global class satisfies the dual condition along `j` exactly when its localization lies in
`L_v^⊥`. -/
@[simp]
theorem mem_globalUnipotentInertiaDualH1_iff :
    letI := v.localAction j M
    haveI := v.continuousSMul_localAction j M
    x ∈ v.globalUnipotentInertiaDualH1 j hψ hζ ↔
      v.kummerDualLocalization j hψ hζ x ∈
        unipotentInertiaDualH1 p (v.localRestriction j ρbar) ψ.toAddEquiv :=
  AddSubgroup.mem_comap

/-- **The dual condition does not depend on the embedding.** Two embeddings `j`, `j'` differ by some
`g ∈ G_F`; the action of `g` on `M` identifies the two local modules and the two conditions, and
conjugation by `g` acts trivially on `H¹(G_F, M)`. -/
theorem globalUnipotentInertiaDualH1_eq_of_embedding
    (j' : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    v.globalUnipotentInertiaDualH1 j hψ hζ = v.globalUnipotentInertiaDualH1 j' hψ hζ := by
  suffices h : ∀ j j' : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
      v.globalUnipotentInertiaDualH1 j hψ hζ ≤ v.globalUnipotentInertiaDualH1 j' hψ hζ from
    (h j j').antisymm (h j' j)
  intro j j' x hx
  obtain ⟨g, hg⟩ := v.exists_decompositionMap_eq_conj j j'
  rw [mem_globalUnipotentInertiaDualH1_iff] at hx ⊢
  have := v.continuousSMul_localAction j M
  have := v.continuousSMul_localAction j' M
  -- `m ↦ g • m` maps `M` with the action along `j'` equivariantly to `M` with the action along `j`,
  -- and preserves the condition on first-order lifts.
  have hmem := explicitCoeff1_precomp_mem_unipotentInertiaDualH1 (actM := v.localAction j' M)
    (actM' := v.localAction j M) (ρ := v.localRestriction j' ρbar) (ψ := ψ.toAddEquiv)
    (v.smulLocalActionHom M g hg) (fun σ _ m hm ↦ by
      have hσ : v.localRestriction j ρbar σ =
          MulAut.conj (ρbar g) (v.localRestriction j' ρbar σ) := by simp [hg, mul_assoc]
      have hgm : (ψ.toAddEquiv (g • m) : Matrix (Fin 2) (Fin 2) k) =
          GeneralLinearGroup.innerAut (ρbar g) (ψ.toAddEquiv m) := by
        simp [hψ, adRepresentation_apply, GeneralLinearGroup.innerAut_apply]
      rw [smulLocalActionHom_apply, hσ, hgm, charpoly_firstOrderMatrix_conj, hm]) hx
  convert hmem using 1
  rw [kummerDualLocalization_apply, kummerDualLocalization_apply]
  refine explicitMap1_eq_explicitCoeff1_of_conj (actN := _) (actN' := _) g hg _ _ (fun m ↦ ?_) x
  refine InternalHom.ext (AddMonoidHom.ext fun m' ↦ ?_)
  -- The trace form is invariant under `ad⁰ ρbar`.
  simp [-adZeroTraceDual_apply, InternalHom.toAddMonoidHom_precomp, hψ,
    adZeroTraceDual_adZeroRepresentation]

end Condition

section Protected

variable {k : Type*} [Field k] {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k)}
  [TopologicalSpace M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [DiscreteTopology M] [Finite M]
  [ContinuousConstSMul k M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
  (v : HeightOneSpectrum (𝓞 F))
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
  {ζ : F} (hζ : IsPrimitiveRoot ζ p)
  {x : H1 (Field.absoluteGaloisGroup F) M}

/-- **The dual condition at a protected place is vanishing on inertia.** Let `ρbar` have open kernel
over a field `k` of characteristic `p` with `2 ≠ 0`. If `v` does not divide `p` and the
restriction of `ρbar` to `G_{F_v}` along `j` is protected, then a class of `H¹(G_F, M)` satisfies
`L_v^⊥` along `j` exactly when it vanishes on the image of the inertia group of `F_v`. -/
theorem mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F))) (h2 : (2 : k) ≠ 0)
    (hv : (p : 𝓞 F) ∉ v.asIdeal)
    (hprot : (v.localRestriction j ρbar).IsProtectedAt (inertiaSubgroup (v.adicCompletion F))) :
    x ∈ v.globalUnipotentInertiaDualH1 j hψ hζ ↔
      explicitRes1 (Field.absoluteGaloisGroup F) M
        ((separableClosureInertiaSubgroup (v.adicCompletion F)).map (v.decompositionMap j :
          AbsoluteGaloisGroup (v.adicCompletion F) →* Field.absoluteGaloisGroup F)) x = 0 := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  -- `k` embeds in the finite module `M ≅ ad⁰ ρbar`.
  have : Finite k := Finite.of_injective (fun a ↦ ψ.symm ⟨Matrix.single 0 1 a, by simp⟩)
    fun a b h ↦ by simpa using congrArg (fun m ↦ (ψ m : Matrix (Fin 2) (Fin 2) k) 0 1) h
  let := v.localAction j M
  have := v.continuousSMul_localAction j M
  let := v.finitePadicExtension
  have hp : p.Coprime (ringChar 𝓀[v.adicCompletion F]) :=
    ((CharP.prime_ringChar 𝓀[v.adicCompletion F]).coprime_iff_not_dvd.2
      (mt v.ringChar_residueField_adicCompletion_dvd_iff.1 hv)).symm
  have hc := v.isLocallyConstant_localRestriction j (ρbar.isLocallyConstant_of_isOpen_ker hρ)
  rw [mem_globalUnipotentInertiaDualH1_iff, hprot.unipotentInertiaDualH1_eq_unramifiedH1 hc hp h2
    (v.apply_localAction_smul_eq_adZeroRepresentation_localRestriction j hψ)
    (Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ)) : ℕ),
    kummerDualLocalization_apply]
  exact (v.decompositionMap j).explicitMap1_mem_unramifiedH1_iff
    (adZeroKummerDual_bijective _ _ (by simpa using h2)) _ _

end Protected

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.GaloisRep

section Selmer

variable {k : Type*} [CommRing k] {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k)}
  [TopologicalSpace M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [DiscreteTopology M] [Finite M]
  [ContinuousConstSMul k M] {p : ℕ} [NeZero p] [Algebra (ZMod p) k]
  (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
  {ζ : F} (hζ : IsPrimitiveRoot ζ p) (T P Q : Set (HeightOneSpectrum (𝓞 F)))

/-- **The dual Selmer group `H_Q` with unipotent-inertia conditions at `P`.** For `M ≅ ad⁰ ρbar` and
`μ_p ⊂ F`, the classes of `H¹(G_F, M)` that are unramified outside `T ∪ P ∪ Q`, satisfy the dual
condition `L_v^⊥` at every `v ∈ P` (along every embedding `Fˢ →ₐ[F] F_vˢ`, or equivalently along
one, by `mem_unipotentInertiaDualSelmerH1_iff_of_embedding`), and are locally trivial at every place
of `Q`. No condition is imposed at the places of `T` outside `P` and `Q`. -/
noncomputable def unipotentInertiaDualSelmerH1 :
    Submodule k (H1 (Field.absoluteGaloisGroup F) M) :=
  unramifiedOutsideH1 F k M (T ∪ P ∪ Q) ⊓
    (⨅ (v ∈ P) (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      v.globalUnipotentInertiaDualH1 j hψ hζ) ⊓ locallyTrivialH1 F k M Q

variable {T P Q}

/-- The defining conditions of the dual Selmer group `H_Q`. -/
@[simp]
theorem mem_unipotentInertiaDualSelmerH1_iff {x : H1 (Field.absoluteGaloisGroup F) M} :
    x ∈ unipotentInertiaDualSelmerH1 hψ hζ T P Q ↔
      x ∈ unramifiedOutsideH1 F k M (T ∪ P ∪ Q) ∧
        (∀ v ∈ P, ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
          x ∈ v.globalUnipotentInertiaDualH1 j hψ hζ) ∧ x ∈ locallyTrivialH1 F k M Q := by
  simp only [unipotentInertiaDualSelmerH1, Submodule.mem_inf, Submodule.mem_iInf, and_assoc]

/-- The classes of `H_Q` are unramified outside `T ∪ P ∪ Q`. -/
theorem unipotentInertiaDualSelmerH1_le_unramifiedOutsideH1 :
    unipotentInertiaDualSelmerH1 hψ hζ T P Q ≤ unramifiedOutsideH1 F k M (T ∪ P ∪ Q) :=
  inf_le_left.trans inf_le_left

/-- The dual condition at `v ∈ P` may be tested along one embedding `j v`. -/
theorem mem_unipotentInertiaDualSelmerH1_iff_of_embedding {x : H1 (Field.absoluteGaloisGroup F) M}
    (j : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    x ∈ unipotentInertiaDualSelmerH1 hψ hζ T P Q ↔
      x ∈ unramifiedOutsideH1 F k M (T ∪ P ∪ Q) ∧
        (∀ v ∈ P, x ∈ v.globalUnipotentInertiaDualH1 (j v) hψ hζ) ∧
          x ∈ locallyTrivialH1 F k M Q := by
  rw [mem_unipotentInertiaDualSelmerH1_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun v _ ↦
    ⟨fun h ↦ h (j v), fun h j' ↦ ?_⟩
  rwa [v.globalUnipotentInertiaDualH1_eq_of_embedding j' hψ hζ (j v)]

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

/-- The dual Selmer group `H_Q` is finite when `T` and `P` are finite, for every `Q`. -/
theorem finite_unipotentInertiaDualSelmerH1 (hT : T.Finite) (hP : P.Finite) :
    Finite (unipotentInertiaDualSelmerH1 hψ hζ T P Q) := by
  have := finite_unramifiedOutsideH1 ((hT.union hP).union Set.finite_empty) k M
  rw [unipotentInertiaDualSelmerH1_eq_empty_inf_locallyTrivialH1]
  exact Finite.Set.subset _
    (inf_le_left.trans (unipotentInertiaDualSelmerH1_le_unramifiedOutsideH1 hψ hζ))

end Selmer

section Protected

variable {k : Type*} [Field k] {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  {ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k)}
  [TopologicalSpace M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [DiscreteTopology M] [Finite M]
  [ContinuousConstSMul k M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
  (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M), ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
  {ζ : F} (hζ : IsPrimitiveRoot ζ p) {T P Q : Set (HeightOneSpectrum (𝓞 F))}

/-- **The dual Selmer group through inertia and decomposition groups.** Let `ρbar` have open kernel
over a field of characteristic `p` with `2 ≠ 0`, and let `P` consist of places prime to `p`
at which `ρbar` is protected. Then `H_Q` is the group of the classes that are unramified outside
`(T \ P) ∪ Q` and locally trivial at `Q`. In particular, when `T` and `P` are disjoint, `H_∅` is
the group of the classes unramified outside `T`. -/
theorem unipotentInertiaDualSelmerH1_eq_unramifiedOutsideH1_inf_locallyTrivialH1
    (hρ : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F))) (h2 : (2 : k) ≠ 0)
    (hP : ∀ v ∈ P, (p : 𝓞 F) ∉ v.asIdeal)
    (hprot : ∀ v ∈ P, ∃ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
      (v.localRestriction j ρbar).IsProtectedAt (inertiaSubgroup (v.adicCompletion F))) :
    unipotentInertiaDualSelmerH1 hψ hζ T P Q =
      unramifiedOutsideH1 F k M (T \ P ∪ Q) ⊓ locallyTrivialH1 F k M Q := by
  ext x
  have hdual (v) (hv : v ∈ P) (j) :=
    v.mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero j hψ hζ (x := x) hρ h2 (hP v hv)
      ((hprot v hv).elim fun j' hj' ↦
        (v.isProtectedAt_localRestriction_iff_of_embedding j j').2 hj')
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

end Protected

end TauCeti.GaloisRep
