/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Jet
public import TauCeti.Geometry.Manifold.DifferentialOperator.Peetre.Section

/-!
# Peetre's theorem through jet bundles

Let `V` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff
boundaryless manifold `M`, let `W` be a real vector bundle over `M`, and let `P` be a linear map
from the smooth sections `Γ(V)` to the sections of `W` which is *local* on an open set `U`:
`(P s) x = 0` whenever `x ∈ U` and `s` vanishes near `x`. Suppose also that every value `P s` is
continuous on `U`; no continuity of `P` itself, as an operator, is assumed. Peetre's theorem
(`LinearMap.exists_apply_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top`) bounds the order of
`P` over every compact `K ⊆ U`. This file states the conclusion through the bundle
`JᵣV` of `r`-jets of sections (`TauCeti.JetBundle`) and the `r`-jet `jʳs(x)` of a section at a
point:

* **jet form**: there is `r` with `(P s) x = (P t) x` whenever `x ∈ K` and `jʳs(x) = jʳt(x)`
  (`LinearMap.exists_apply_eq_apply_of_jet_eq`);
* **fibrewise factorization**: there are `r` and linear maps `A_x : (JᵣV)_x → W_x` with
  `(P s) x = A_x (jʳs(x))` for every `x ∈ K` (`LinearMap.exists_apply_eq_apply_jet`);
* **smooth coefficients**: when `P` takes values in the smooth sections of a smooth bundle `W`,
  the `A_x` can be taken continuous and depending smoothly on `x` over the interior of `K`
  (`LinearMap.exists_apply_eq_apply_jet_and_contMDiffOn`). So over the interior of every compact
  subset of `U`, the operator `P` is a smooth bundle map `JᵣV → W` applied to the jet prolongation
  `s ↦ jʳs`, that is, a differential operator with smooth coefficients;
* **compact manifolds**: on a compact `M`, a linear map `P : Γ(V) → Γ(W)` is local if and only if
  it is `s ↦ (x ↦ A_x (jʳs(x)))` for some `r` and some smooth section `A` of `Hom(JᵣV, W)`
  (`LinearMap.exists_apply_eq_apply_jet_iff_apply_eq_zero_of_eventuallyEq`).

The jet form follows from the vanishing-ideal form, since two smooth sections have the same `r`-jet
at `x` exactly when their difference lies in `I_x ^ (r + 1) Γ(V)`, where `I_x` is the ideal of
smooth functions vanishing at `x`
(`TauCeti.JetBundle.jet_eq_jet_iff_sub_mem_smoothVanishingIdeal_pow_smul_top`). Every `r`-jet at
`x` is the jet of a smooth section (`TauCeti.JetBundle.jetLinearMap_surjective`), so a linear map
of sections whose value at `x` only depends on the `r`-jet at `x` factors through `(JᵣV)_x`
(`LinearMap.liftOfSurjective`). A fibrewise factor through jets of an operator with smooth values
is smooth (`TauCeti.JetBundle.contMDiffOn_hom_of_forall_apply_jet_eq`).

The bound on the order holds over compact sets only: on a countable disjoint union of circles a
local operator need not have any finite order
(`AddCircle.sigmaOperator_pow_timeDerivation_notMem_differentialOperators`).

## Main results

* `LinearMap.exists_apply_eq_apply_of_jet_eq`: Peetre's theorem in jet form.
* `LinearMap.exists_apply_eq_apply_jet`: a local operator factors fibrewise through `r`-jets over
  every compact subset of `U`.
* `LinearMap.exists_apply_eq_apply_jet_and_contMDiffOn`: for an operator between smooth sections,
  the factor can be taken smooth over the interior of the compact set.
* `LinearMap.exists_apply_eq_apply_jet_iff_apply_eq_zero_of_eventuallyEq`: on a compact manifold,
  local operators between smooth sections are the operators given by smooth bundle maps out of a
  jet bundle.

## References

* J. Peetre, *Réctification à l'article « Une caractérisation abstraite des opérateurs
  différentiels »*, Math. Scand. 8 (1960), 116–120.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Theorem 19.1 and §§12.2–12.5.
-/

public section

open Bundle Set Filter TauCeti TauCeti.JetBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- **Peetre's theorem** for sections, in jet form. Let `P` be a linear map from the smooth
sections of `V` to the sections of `W` which is local on an open set `U` and has values continuous
on `U`. For every compact `K ⊆ U` there is `r` such that `(P s) x = (P t) x` whenever `x ∈ K` and
the smooth sections `s` and `t` have the same `r`-jet at `x`. -/
theorem exists_apply_eq_apply_of_jet_eq
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Π x, W x) {U : Set M} (hU : IsOpen U)
    (hloc : ∀ s : Cₛ^∞⟮I; F, V⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0)
    (hcont : ∀ s, ContinuousOn (fun x ↦ TotalSpace.mk' F' x (P s x)) U) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∀ x ∈ K, ∀ s t : Cₛ^∞⟮I; F, V⟯, jet I F r s x = jet I F r t x → P s x = P t x := by
  obtain ⟨r, hr⟩ :=
    exists_apply_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top P hU hloc hcont hK hKU
  refine ⟨r, fun x hx s t hst ↦ ?_⟩
  have h := hr x hx _ ((jet_eq_jet_iff_sub_mem_smoothVanishingIdeal_pow_smul_top s t).1 hst)
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at h

/-- **Peetre's theorem** for sections, as a fibrewise factorization through jets. Let `P` be a
linear map from the smooth sections of `V` to the sections of `W` which is local on an open set `U`
and has values continuous on `U`. For every compact `K ⊆ U` there are `r` and linear maps
`A_x : (JᵣV)_x → W_x` with `(P s) x = A_x (jʳs(x))` for every `x ∈ K` and every smooth section
`s`. -/
theorem exists_apply_eq_apply_jet
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Π x, W x) {U : Set M} (hU : IsOpen U)
    (hloc : ∀ s : Cₛ^∞⟮I; F, V⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0)
    (hcont : ∀ s, ContinuousOn (fun x ↦ TotalSpace.mk' F' x (P s x)) U) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∃ A : Π x, JetBundle I F V r x →ₗ[ℝ] W x,
      ∀ x ∈ K, ∀ s : Cₛ^∞⟮I; F, V⟯, P s x = A x (jet I F r s x) := by
  obtain ⟨r, hr⟩ := exists_apply_eq_apply_of_jet_eq P hU hloc hcont hK hKU
  -- At `x ∈ K`, the map `s ↦ (P s) x` kills the kernel of the surjective map `s ↦ jʳs(x)`, so it
  -- factors through it.
  have hker : ∀ x ∈ K, ker (jetLinearMap I F V r x) ≤ ker (proj x ∘ₗ P) := fun x hx s hs ↦ by
    have h := hr x hx s 0 (by
      rw [← jetLinearMap_apply, LinearMap.mem_ker.1 hs, ContMDiffSection.coe_zero, jet_zero])
    rw [map_zero, Pi.zero_apply] at h
    simpa using h
  choose! A hA using fun x (hx : x ∈ K) ↦
    (⟨(jetLinearMap I F V r x).liftOfSurjective (jetLinearMap_surjective x) ⟨_, hker x hx⟩,
      fun s ↦ by rw [← jetLinearMap_apply, equivOfSurjective_apply, comp_apply, proj_apply]⟩ :
      ∃ A : JetBundle I F V r x →ₗ[ℝ] W x, ∀ s : Cₛ^∞⟮I; F, V⟯, P s x = A (jet I F r s x))
  exact ⟨r, A, hA⟩

section Smooth

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [ContMDiffVectorBundle ∞ F' W I]

/-- **Peetre's theorem** for operators between smooth sections, with smooth coefficients. Let
`P : Γ(V) → Γ(W)` be a linear map between the smooth sections of two smooth vector bundles which is
local on an open set `U`. For every compact `K ⊆ U` there are `r` and continuous linear maps
`A_x : (JᵣV)_x → W_x` with `(P s) x = A_x (jʳs(x))` for every `x ∈ K` and every smooth section `s`,
such that `x ↦ A_x` is a smooth section of `Hom(JᵣV, W)` over the interior of `K`. -/
theorem exists_apply_eq_apply_jet_and_contMDiffOn
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) {U : Set M} (hU : IsOpen U)
    (hloc : ∀ s : Cₛ^∞⟮I; F, V⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∃ A : Π x, JetBundle I F V r x →L[ℝ] W x,
      (∀ x ∈ K, ∀ s : Cₛ^∞⟮I; F, V⟯, P s x = A x (jet I F r s x)) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, SymmetricJet ℝ E F r →L[ℝ] F')) ∞
        (fun x ↦ TotalSpace.mk' (SymmetricJet ℝ E F r →L[ℝ] F') x (A x)) (interior K) := by
  obtain ⟨r, A, hA⟩ := exists_apply_eq_apply_jet
    (pi (ContMDiffSection.evalLinearMap I F' ∞ W) ∘ₗ P) hU (fun s x hx hs ↦ by
      simpa using hloc s x hx hs) (fun s ↦ by simpa using (P s).contMDiff.continuous.continuousOn)
    hK hKU
  -- The fibres of `JᵣV` are finite-dimensional and Hausdorff, so linear maps out of them are
  -- continuous.
  let A' : Π x, JetBundle I F V r x →L[ℝ] W x := fun x ↦
    haveI := FiberBundle.t2Space (SymmetricJet ℝ E F r) (JetBundle I F V r) x
    haveI := VectorBundle.finiteDimensional ℝ (SymmetricJet ℝ E F r) (JetBundle I F V r) x
    (A x).toContinuousLinearMap
  have hA' : ∀ x ∈ K, ∀ s : Cₛ^∞⟮I; F, V⟯, P s x = A' x (jet I F r s x) := fun x hx s ↦ by
    simpa [A'] using hA x hx s
  exact ⟨r, A', hA', contMDiffOn_hom_of_forall_apply_jet_eq isOpen_interior
    (fun s ↦ (P s).contMDiff.contMDiffOn) fun x hx s ↦ (hA' x (interior_subset hx) s).symm⟩

/-- **Local operators on a compact manifold are given by smooth bundle maps out of jet bundles.**
On a compact manifold `M`, a linear map `P : Γ(V) → Γ(W)` between the smooth sections of two smooth
vector bundles is local, that is `(P s) x = 0` whenever `s` vanishes near `x`, if and only if there
are `r` and a smooth section `A` of `Hom(JᵣV, W)` with `(P s) x = A_x (jʳs(x))` for all smooth
sections `s` and all points `x`. No continuity of `P` is assumed. -/
theorem exists_apply_eq_apply_jet_iff_apply_eq_zero_of_eventuallyEq [CompactSpace M]
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) :
    (∃ r : ℕ, ∃ A : Cₛ^∞⟮I; SymmetricJet ℝ E F r →L[ℝ] F',
        fun x ↦ JetBundle I F V r x →L[ℝ] W x⟯,
      ∀ (s : Cₛ^∞⟮I; F, V⟯) (x : M), P s x = A x (jet I F r s x)) ↔
      ∀ (s : Cₛ^∞⟮I; F, V⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0 := by
  constructor
  · rintro ⟨r, A, hA⟩ s x hs
    rw [hA, jet_congr_of_eventuallyEq (t := 0) hs, jet_zero, map_zero]
  · intro hloc
    obtain ⟨r, A, hA, hAs⟩ := exists_apply_eq_apply_jet_and_contMDiffOn P isOpen_univ
      (fun s x _ ↦ hloc s x) isCompact_univ subset_rfl
    rw [interior_univ, contMDiffOn_univ] at hAs
    exact ⟨r, ⟨A, hAs⟩, fun s x ↦ hA x (mem_univ x) s⟩

end Smooth

end LinearMap
