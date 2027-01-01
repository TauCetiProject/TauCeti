/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Vanishing
import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

/-!
# Continuous first cohomology on inertia and decomposition groups

Let `E` be a field, `G_E = Field.absoluteGaloisGroup E`, `O = integralClosure (𝓞 E) E^alg`, and
`Q` a prime ideal of `O` with decomposition group `D_Q = decompositionGroup E Q` and inertia group
`I_Q = inertiaGroup E Q`.

This file establishes the class-level continuous `H¹` criteria for `I_Q` and `D_Q`:

* `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq` and
  `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq`: for a perfect field
  `E`, vanishing of the restriction of `x ∈ H¹(G_E, M)` to `I_Q` or `D_Q` depends only on the
  underlying prime `Q.under (𝓞 E)`.
* `TauCeti.GaloisRep.existsUnique_explicitInfl1_eq_explicitRes1_decompositionGroup`: for any `T1`
  `G_E`-module `M` and any class `x ∈ H¹(G_E, M)` unramified at `Q`, the restriction of `x` to
  `D_Q` descends uniquely along inflation to a class `y ∈ H¹(D_Q ⧸ I_Q, M^{I_Q})`, and vanishes
  on `D_Q` if and only if `H1.evalCoinvariants [φ] y = 0` in `M^{I_Q} ⧸ ([φ] - 1)M^{I_Q}`.
* `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero`: when
  `I_Q` acts trivially on a `T1` module `M` and `x` is unramified at `Q`, `x` restricts to `0` on
  `D_Q` if and only if `H1.evalCoinvariants φ x = 0` in `M ⧸ (φ - 1)M`.
* `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_of_explicitRes1_decompositionGroup_eq_zero`:
  a class vanishing on `D_Q` is unramified at `Q`.

For a field `E` (a number field in applications), a coefficient semiring `k` acting on `M` and a
set `T` of height-one primes of `𝓞 E`,
`TauCeti.GaloisRep.unramifiedOutsideH1 E k M T` is the submodule of `H¹(G_E, M)` of the classes
unramified at every prime above every height-one prime outside `T`. It is the analogue, as a
`k`-submodule, of `TauCeti.RestrictedRamification.unramifiedOutsideH1`, whose classes are identified
with `H¹(G_{E,T}, M)`. That one uses the images of the inertia groups of the completions; this one
uses the inertia groups of primes of `integralClosure (𝓞 E) E^alg` in `Field.absoluteGaloisGroup E`,
as Taylor–Wiles data and Chebotarev selection do. The two are compared in
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Place/Padic/Cohomology.lean`.
`TauCeti.GaloisRep.locallyTrivialH1 E k M U` is the submodule of the classes vanishing on the
decomposition groups above every place of `U`. Since inertia lies in decomposition groups, the
classes unramified outside `T ∪ U` and locally trivial at `U` are unramified outside `T`
(`TauCeti.GaloisRep.unramifiedOutsideH1_union_inf_locallyTrivialH1_le`). The Taylor–Wiles method
uses this to pass from the level `T ∪ Q` augmented by a set `Q` of places back to the level `T`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §§5–6.
-/

public section

noncomputable section

open NumberField TauCeti TauCeti.ContCohomology groupCohomology
open scoped Pointwise

namespace TauCeti.GaloisRep

section Independence

variable {E : Type*} [Field E] [PerfectField E] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M]

/-- **Independence of the prime above `v` for unramified classes.** For primes `Q₁` and `Q₂` of
`integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class `x ∈ H¹(G_E, M)` is
unramified at `Q₁` if and only if it is unramified at `Q₂`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₂) x = 0 := by
  obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q₁ Q₂ hQ
  exact explicitRes1_eq_zero_iff_of_eq_map_conj hσ x

/-- **Independence of the prime above `v` for vanishing on decomposition groups.** For primes `Q₁`
and `Q₂` of `integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class
`x ∈ H¹(G_E, M)` restricts to `0` on `D_{Q₁}` if and only if it restricts to `0` on `D_{Q₂}`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₂) x = 0 := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq Q₁ Q₂ hQ
  exact explicitRes1_eq_zero_iff_of_eq_map_conj
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj σ Q₁) x

end Independence

section FrobeniusCriteria

variable {E : Type*} [Field E] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [T1Space M] [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M]

/-- **Inflation-restriction Frobenius criterion for vanishing on `D_Q`.** Let `M` be a `T1`
`G_E`-module, `φ` an arithmetic Frobenius at a prime `Q`, and `x ∈ H¹(G_E, M)` unramified at `Q`.
Then `explicitRes1 _ M (decompositionGroup E Q) x` is inflated from a unique class
`y ∈ H¹(D_Q ⧸ I_Q, M^{I_Q})`, and vanishes if and only if `H1.evalCoinvariants [φ] y = 0` in
`M^{I_Q} ⧸ ([φ] - 1)M^{I_Q}`. -/
theorem existsUnique_explicitInfl1_eq_explicitRes1_decompositionGroup
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    [ContinuousSMul
      (decompositionGroup E Q ⧸ (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
      (FixedPoints.addSubgroup ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) M)]
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q)
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hunram : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0) :
    ∃! y : H1 (decompositionGroup E Q ⧸ (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
        (FixedPoints.addSubgroup ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) M),
      explicitInfl1 (decompositionGroup E Q) M
          ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) y =
        explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x ∧
      (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
        H1.evalCoinvariants
          (QuotientGroup.mk (s := (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
            ⟨φ, hφ.mem_stabilizer⟩) y = 0) := by
  set D := decompositionGroup E Q
  set I := (inertiaGroup E Q).subgroupOf D
  have hresI : explicitRes1 D M I (explicitRes1 (Field.absoluteGaloisGroup E) M D x) = 0 := by
    rw [Subgroup.explicitRes1_explicitRes1_eq_zero_iff D I x,
      Subgroup.map_subgroupOf_eq_of_le (Ideal.inertia_le_stabilizer Q)]
    exact hunram
  obtain ⟨y, hy⟩ := (explicitInfRes_exact D M I).ge (AddMonoidHom.mem_ker.mpr hresI)
  have hdense := dense_zpowers_quotientMk_of_isArithFrobAtIntegralPrime hφ
  have hy_iff : y = 0 ↔ H1.evalCoinvariants (QuotientGroup.mk (s := I) ⟨φ, hφ.mem_stabilizer⟩) y =
      0 := by
    refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
    induction y using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨m, hm⟩ := (H1.evalCoinvariants_mk_eq_zero_iff _ c).mp h
      exact H1_mk_eq_zero_of_dense_zpowers hdense c m hm
  have hiff : explicitRes1 (Field.absoluteGaloisGroup E) M D x = 0 ↔
      H1.evalCoinvariants (QuotientGroup.mk (s := I) ⟨φ, hφ.mem_stabilizer⟩) y = 0 := by
    rw [← hy, ← hy_iff]
    exact ⟨fun h ↦ explicitInfl1_injective D M I (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩
  exact ⟨y, ⟨hy, hiff⟩, fun y' hy' ↦ explicitInfl1_injective D M I (hy'.1.trans hy.symm)⟩

/-- **Frobenius coinvariant criterion for vanishing on `D_Q` under trivial inertia.** Let `M` be a
`T1` `G_E`-module on which `I_Q` acts trivially, `φ` an arithmetic Frobenius at `Q`, and
`x ∈ H¹(G_E, M)` an unramified class at `Q`. Then `x` restricts to `0` on `D_Q` if and only if
`H1.evalCoinvariants φ x = 0`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    (htriv : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i • x = x)
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q)
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hunram : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
      H1.evalCoinvariants φ x = 0 := by
  refine (decompositionGroup E Q).explicitRes1_eq_zero_iff_evalCoinvariants_eq_zero
    hφ.mem_stabilizer fun z hz hzφ g hg ↦ ?_
  have hzI : ∀ i ∈ inertiaGroup E Q, (z : Field.absoluteGaloisGroup E → M) i = 0 := fun i hi ↦
    ((inertiaGroup E Q).explicitRes1_mk_eq_zero_iff_of_smul_eq_self
      (fun u m ↦ htriv u u.property m) z).mp (hz.symm ▸ hunram) ⟨i, hi⟩
  have hzprop := mem_Z1_iff.mp z.property
  exact hzprop.2.apply_eq_zero_of_mem_decompositionGroup hzprop.1 hφ hzI hzφ hg

end FrobeniusCriteria

section LocallyTrivial

variable {E : Type*} [Field E] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M]

/-- **Locally trivial classes are unramified.** A class of `H¹(G_E, M)` that restricts to `0` on
the decomposition group `D_Q` of a prime `Q` restricts to `0` on the inertia group `I_Q ≤ D_Q`. -/
theorem explicitRes1_inertiaGroup_eq_zero_of_explicitRes1_decompositionGroup_eq_zero
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hx : explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 :=
  explicitRes1_eq_zero_of_forall_conj_mem M (g := 1)
    (fun σ hσ ↦ by simpa using Ideal.inertia_le_stabilizer Q hσ) hx

end LocallyTrivial

section UnramifiedOutside

open IsDedekindDomain

variable (E : Type*) [Field E] (k : Type*) [Semiring k] (M : Type*)
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M] [Module k M]
  [SMulCommClass (Field.absoluteGaloisGroup E) k M] [ContinuousConstSMul k M]

/-- **Classes unramified outside a set of places.** For a set `T` of height-one primes of `𝓞 E`
(finite places when `E` is a number field), the classes of `H¹(G_E, M)` that restrict to `0` on
the inertia group `I_Q` of every maximal ideal `Q` of `integralClosure (𝓞 E) E^alg` lying over a
height-one prime outside `T`. -/
def unramifiedOutsideH1 (T : Set (HeightOneSpectrum (𝓞 E))) :
    Submodule k (H1 (Field.absoluteGaloisGroup E) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 E)) (_ : v ∉ T)
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q.IsMaximal)
    (_ : Q.under (𝓞 E) = v.asIdeal), LinearMap.ker ((inertiaGroup E Q).explicitRes1Linear (k := k))

/-- **Classes locally trivial at a set of places.** For a set `U` of height-one primes of `𝓞 E`
(finite places when `E` is a number field), the classes of `H¹(G_E, M)` that restrict to `0` on
the decomposition group `D_Q` of every maximal ideal `Q` of `integralClosure (𝓞 E) E^alg` lying
over a prime of `U`. -/
def locallyTrivialH1 (U : Set (HeightOneSpectrum (𝓞 E))) :
    Submodule k (H1 (Field.absoluteGaloisGroup E) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 E)) (_ : v ∈ U)
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q.IsMaximal)
    (_ : Q.under (𝓞 E) = v.asIdeal),
      LinearMap.ker ((decompositionGroup E Q).explicitRes1Linear (k := k))

/-- `unramifiedOutsideH1 E k M T` is the intersection, over the maximal ideals `Q` above the
height-one primes outside `T`, of the kernels of restriction to `I_Q`. -/
theorem unramifiedOutsideH1_def (T : Set (HeightOneSpectrum (𝓞 E))) :
    unramifiedOutsideH1 E k M T =
      ⨅ (v : HeightOneSpectrum (𝓞 E)) (_ : v ∉ T)
        (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q.IsMaximal)
        (_ : Q.under (𝓞 E) = v.asIdeal),
          LinearMap.ker ((inertiaGroup E Q).explicitRes1Linear (k := k)) :=
  (rfl)

/-- `locallyTrivialH1 E k M U` is the intersection, over the maximal ideals `Q` above the primes of
`U`, of the kernels of restriction to `D_Q`. -/
theorem locallyTrivialH1_def (U : Set (HeightOneSpectrum (𝓞 E))) :
    locallyTrivialH1 E k M U =
      ⨅ (v : HeightOneSpectrum (𝓞 E)) (_ : v ∈ U)
        (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q.IsMaximal)
        (_ : Q.under (𝓞 E) = v.asIdeal),
          LinearMap.ker ((decompositionGroup E Q).explicitRes1Linear (k := k)) :=
  (rfl)

variable {E k M} {T U : Set (HeightOneSpectrum (𝓞 E))} {x : H1 (Field.absoluteGaloisGroup E) M}

/-- A class is unramified outside `T` exactly when it vanishes on the inertia group of every
maximal ideal above every finite place outside `T`. -/
@[simp]
theorem mem_unramifiedOutsideH1_iff :
    x ∈ unramifiedOutsideH1 E k M T ↔ ∀ v ∉ T,
      ∀ Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)), Q.IsMaximal →
        Q.under (𝓞 E) = v.asIdeal →
          explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 := by
  simp [unramifiedOutsideH1_def]

/-- A class is locally trivial at `U` exactly when it vanishes on the decomposition group of every
maximal ideal above every place of `U`. -/
@[simp]
theorem mem_locallyTrivialH1_iff :
    x ∈ locallyTrivialH1 E k M U ↔ ∀ v ∈ U,
      ∀ Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)), Q.IsMaximal →
        Q.under (𝓞 E) = v.asIdeal →
          explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 := by
  simp [locallyTrivialH1_def]

/-- Every class is unramified outside the set of all places. -/
@[simp]
theorem unramifiedOutsideH1_univ : unramifiedOutsideH1 E k M Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_unramifiedOutsideH1_iff.2 fun _ hv ↦ absurd (Set.mem_univ _) hv

/-- Every class is locally trivial at the empty set of places. -/
@[simp]
theorem locallyTrivialH1_empty : locallyTrivialH1 E k M ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_locallyTrivialH1_iff.2 fun _ hv ↦ absurd hv (Set.notMem_empty _)

/-- Allowing ramification at more places gives more classes. -/
theorem unramifiedOutsideH1_mono (h : T ⊆ U) :
    unramifiedOutsideH1 E k M T ≤ unramifiedOutsideH1 E k M U := fun _ hx ↦
  mem_unramifiedOutsideH1_iff.2 fun v hv ↦ mem_unramifiedOutsideH1_iff.1 hx v fun hvT ↦ hv (h hvT)

/-- Requiring local triviality at more places gives fewer classes. -/
theorem locallyTrivialH1_anti (h : T ⊆ U) :
    locallyTrivialH1 E k M U ≤ locallyTrivialH1 E k M T := fun _ hx ↦
  mem_locallyTrivialH1_iff.2 fun v hv ↦ mem_locallyTrivialH1_iff.1 hx v (h hv)

/-- **Locally trivial classes at `U` are unramified there.** A class unramified outside `T ∪ U`
and locally trivial at `U` is unramified outside `T`. -/
theorem unramifiedOutsideH1_union_inf_locallyTrivialH1_le (T U : Set (HeightOneSpectrum (𝓞 E))) :
    unramifiedOutsideH1 E k M (T ∪ U) ⊓ locallyTrivialH1 E k M U ≤ unramifiedOutsideH1 E k M T := by
  rintro x ⟨hxT, hxU⟩
  refine mem_unramifiedOutsideH1_iff.2 fun v hv Q hQ hQv ↦ ?_
  by_cases hvU : v ∈ U
  · exact explicitRes1_inertiaGroup_eq_zero_of_explicitRes1_decompositionGroup_eq_zero Q
      (mem_locallyTrivialH1_iff.1 hxU v hvU Q hQ hQv)
  · exact mem_unramifiedOutsideH1_iff.1 hxT v (by simp [hv, hvU]) Q hQ hQv

end UnramifiedOutside

end TauCeti.GaloisRep
