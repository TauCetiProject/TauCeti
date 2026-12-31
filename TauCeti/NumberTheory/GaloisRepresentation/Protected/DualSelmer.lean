/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.GaloisRepresentation.UnipotentInertia.DualSelmer
import TauCeti.NumberTheory.GaloisRepresentation.Protected.Duality
import TauCeti.NumberTheory.GaloisRepresentation.Protected.Restriction
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Cohomology
import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension

/-!
# The dual Selmer group with a protected place

Let `F` be a number field containing a primitive `p`-th root of unity, let `k` be a field of
characteristic `p ≠ 2`, let `ρbar : G_F →* GL₂(k)` be a homomorphism with open kernel, and let `M`
be a finite discrete `G_F`-module identified with `ad⁰ ρbar`. For sets `T`, `P`, `Q` of finite
places, `TauCeti.GaloisRep.unipotentInertiaDualSelmerH1` is the dual Selmer group `H_Q` of the
classes of `H¹(G_F, M)` that are unramified outside `T ∪ P ∪ Q`, satisfy the dual unipotent-inertia
condition `L_v^⊥` (`IsDedekindDomain.HeightOneSpectrum.globalUnipotentInertiaDualH1`) at the places
of `P` and are locally trivial at `Q`. This file computes both at places where `ρbar` is protected.

At a place `v ∈ P` prime to `p` where `ρbar` is protected, the dual condition is vanishing on
inertia above `v`. When this holds at every place of `P`, and `P` is disjoint from `T`, `H_Q` is the
group of the classes unramified outside `T ∪ Q` and locally trivial at `Q`
(`TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_unramifiedOutsideH1_inf_locallyTrivialH1`), and
`H_∅` is the group of the classes unramified outside `T`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero`: at
  a protected place prime to `p`, the dual condition is vanishing on the image of inertia.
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

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.GaloisRep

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

end TauCeti.GaloisRep
