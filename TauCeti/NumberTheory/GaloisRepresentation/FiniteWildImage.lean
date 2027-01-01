/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GrothendieckMonodromy
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.NumberTheory.LocalField.WildInertia.Factorization

/-!
# Finite wild image

Let `K` be a nonarchimedean local field with residue characteristic `p`, absolute Galois group
`G_K`, inertia subgroup `I_K` and wild inertia subgroup `P_K`. The Swan and Artin conductors of a
representation `ρ` of `G_K` are computed from the lower ramification groups of a finite Galois
extension `L/K` through which the wild part of `ρ` factors. This file produces such an `L`.

Say that `L` **kills the wild kernel** of a homomorphism `f` out of `G_K` if `f` is trivial on the
elements of `P_K` that restrict to the identity of `L`. Then:

* A representation of `G_K`, continuous in each vector, on a finite-dimensional vector space over a
  normed extension `E` of `ℚ_ℓ` with `ℓ ≠ p`, such as a finite extension of `ℚ_ℓ` or an algebraic
  closure of `ℚ_ℓ`, is trivial on the wild elements of a neighbourhood of `1`
  (`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`): on a small open subgroup of
  inertia it factors through the `ℓ`-adic tame character, which is trivial on `P_K`. Hence a
  finite Galois `L` kills its wild kernel
  (`exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous`).
* The image `ρ (P_K)` is a finite `p`-group: it is finite
  (`finite_image_wildInertiaSubgroup_of_continuous`), and every element of it has `p`-power order
  (`exists_pow_ringChar_pow_eq_one_of_mem_wildInertiaSubgroup_of_continuous`).

For such an `L`, the restriction of `ρ` to `P_K` factors uniquely through the first lower
ramification group `G_1(L/K)`; this factorization, its image, its equivariance and its dependence on
`L` are in `TauCeti.NumberTheory.LocalField.WildInertia.Factorization`, for an arbitrary
homomorphism out of `G_K`. If `ρ` takes finitely many values on `I_K`, then
`exists_ker_restrictNormalHom_inf_le_ker_of_finite_image`, in
`TauCeti.FieldTheory.Galois.FiniteLevel.Kernel`, gives a finite Galois `L` for which the restriction
of `ρ` to `I_K` factors through `G_0(L/K)`
(`MonoidHom.existsUnique_forall_mem_inertiaSubgroup_apply_eq`, in
`TauCeti.NumberTheory.LocalField.Unramified.Inertia.Factorization`).

## References

* D. Ulmer, *Conductors of `ℓ`-adic representations*, Proc. Amer. Math. Soc. 144 (2016),
  §§4–5.
* J.-P. Serre, *Local Fields*, Chapter IV, §§1–2, and Chapter VI, §2.
-/

public section

open Topology ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [TopologicalSpace V] [IsModuleTopology E V]
  {ρ : Representation E (Field.absoluteGaloisGroup K) V}
include hℓ

/-- **Wild inertia acts trivially near the identity.** Let `ρ` be a representation of `G_K` on a
finite-dimensional vector space over a normed extension `E` of `ℚ_ℓ`, with `ℓ` different from the
residue characteristic, continuous in each vector. Some neighbourhood of `1` in `G_K` has all of
its wild inertia elements in the kernel of `ρ`. -/
theorem exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one
    (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ U ∈ 𝓝 (1 : Field.absoluteGaloisGroup K), ∀ σ ∈ U, σ ∈ wildInertiaSubgroup K → ρ σ = 1 := by
  obtain ⟨J, hJo, hJ⟩ := exists_isOpen_forall_apply_eq_one_of_inertiaPadicTameCharacter_eq_one hℓ
    (ρ := ρ.comp (inertiaSubgroup K).subtype) fun v ↦ (hρ v).comp continuous_subtypeVal
  obtain ⟨t, ht, htJ⟩ := (mem_nhds_subtype _ _ _).1 (hJo.mem_nhds J.one_mem)
  rw [Subgroup.coe_one] at ht
  refine ⟨t, ht, fun σ hσt hσ ↦ ?_⟩
  have hσI := wildInertiaSubgroup_le_inertiaSubgroup K hσ
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  refine hJ ⟨σ, hσI⟩ (htJ (Set.mem_preimage.2 hσt)) ?_
  rw [inertiaPadicTameCharacter_apply, (inertiaTameCharacter_eq_one_iff hσI).2 hσ, map_one]

/-- **An `ℓ`-adic representation has finite wild image: a finite Galois extension kills its wild
kernel.** For `ρ` as in `exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`, some finite
Galois subextension `L` of `K^{alg}/K` has `ρ σ = 1` for every `σ ∈ P_K` restricting to the
identity of `L`. -/
theorem exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous
    (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (AlgEquiv.restrictNormalHom L).ker ⊓ wildInertiaSubgroup K ≤ ρ.ker := by
  obtain ⟨U, hU, hUρ⟩ := exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one hℓ hρ
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_subset (K := K) (L := AlgebraicClosure K) hU
  exact ⟨L, fun σ ⟨hσL, hσ⟩ ↦ hUρ σ (hL hσL) hσ⟩

/-- **The wild image of an `ℓ`-adic representation is finite.** For `ρ` as in
`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one`, `ρ (P_K)` is finite. -/
theorem finite_image_wildInertiaSubgroup_of_continuous (hρ : ∀ v, Continuous (ρ · v)) :
    (ρ '' wildInertiaSubgroup K).Finite := by
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous hℓ hρ
  exact finite_image_wildInertiaSubgroup hL

/-- **The wild image of an `ℓ`-adic representation is a `p`-group.** For `ρ` as in
`exists_mem_nhds_forall_mem_wildInertiaSubgroup_apply_eq_one` and `σ ∈ P_K`, some power `p ^ n` of
the residue characteristic `p` has `ρ σ ^ p ^ n = 1`. -/
theorem exists_pow_ringChar_pow_eq_one_of_mem_wildInertiaSubgroup_of_continuous
    (hρ : ∀ v, Continuous (ρ · v)) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ wildInertiaSubgroup K) :
    ∃ n : ℕ, ρ σ ^ ringChar 𝓀[K] ^ n = 1 := by
  obtain ⟨L, hL⟩ := exists_ker_restrictNormalHom_inf_wildInertiaSubgroup_le_ker_of_continuous hℓ hρ
  exact exists_pow_ringChar_pow_eq_one_of_mem_wildInertiaSubgroup hL hσ

end TauCeti
