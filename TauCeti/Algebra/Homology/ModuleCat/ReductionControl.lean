/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Bockstein
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Tower.Topology
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
import TauCeti.Algebra.Homology.ModuleCat.Cokernel
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.QuotSMulTop

/-!
# Integral control of homology under reduction

For a complex of modules with possible torsion, compare the reductions of its homology
with the homology of its reductions. Write `d` for the outgoing differential in degree `i`.
The two errors in the comparison are controlled independently.

* If `r^a` kills the power torsion of the image of `d`, an integral class vanishing modulo
  `r^(n+a)` belongs to `r^n Hᵢ`. Thus the kernel system is essentially null.
* If `r^b` kills the power torsion of the cokernel of `d`, the image of the transition
  from `n+b` to `n` consists precisely of reductions of integral classes. Thus the cokernel
  system is essentially null and the tower satisfies the Mittag-Leffler condition.

These estimates give the integral comparison with the inverse limit, including the topology,
without requiring injective multiplication on the terms. This is the pro-system argument of
M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
eigenforms*, §1.2, especially Definition 1.2.8 and Propositions 1.2.10–1.2.12, with explicit
shifts for a principal ideal.
-/

public section

open CategoryTheory Limits Pointwise TauCeti

namespace HomologicalComplex

universe v u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) {r : R} {i : ι} {a b : ℕ}

/-- The kernel estimate for integral control. A bound on torsion in the image of the
outgoing differential suffices, even for a complex with torsion in every degree. -/
theorem ker_homologyMap_cokernel_π_le_pow_smul_top
    (ha : ∀ (m : ℕ) (y : (K.d i (c.next i)).hom.range), r ^ m • y = 0 → r ^ a • y = 0)
    (n : ℕ) :
    (homologyMap (cokernel.π (r ^ (n + a) • 𝟙 K)) i).hom.ker ≤
      Ideal.span {r} ^ n • (⊤ : Submodule R (K.homology i)) := by
  let φ := r ^ (n + a) • 𝟙 K
  intro x hx
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective (n := i) rfl x
  rw [LinearMap.mem_ker, homologyMap_moduleCatKerHomologyClass] at hx
  -- Lift the boundary in the reduction and subtract it from the original cycle.
  have hzero : (cokernel φ).d i (c.next i) ((cokernel.π φ).f i 0) = 0 := by simp
  obtain ⟨e, he⟩ := exists_sub_sub_d_mem_range_of_moduleCatKerHomologyClass_eq
    φ rfl rfl z.val 0 ((cokernel.π φ).d_apply_eq_zero_of_d_apply_eq_zero _ _ _ z.property)
    hzero (hx.trans (by
      simp only [map_zero]
      exact (map_zero ((cokernel φ).moduleCatKerHomologyClass rfl)).symm))
  rw [sub_zero] at he
  let d := (K.d i (c.next i)).hom
  have hcycle : z.val - K.d (c.prev i) i e ∈ d.ker :=
    sub_mem z.property (K.range_d_le_ker_d i _ _ (LinearMap.mem_range_self _ e))
  have hsub := LinearMap.comap_pow_smul_top_le_of_bounded_torsion
    d.ker.injective_subtype d.exact_subtype_ker_map.rangeRestrict ha n
  rw [← K.moduleCatKerHomologyClass_sub_d rfl rfl z.val e hcycle z.property]
  apply Submodule.smul_top_le_comap_smul_top _ (K.moduleCatKerHomologyClass rfl)
  apply hsub
  rw [Submodule.mem_comap, Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff]
  obtain ⟨y, hy⟩ := he
  exact ⟨y, by simpa [φ] using hy⟩

/-- The stable image of the transition to exponent `n` is the image of integral homology.
A torsion bound on the cokernel of the outgoing differential gives a uniform shift `b`. -/
theorem range_homologyReductionTower_transitionOfLE
    (hb : ∀ (m : ℕ) (y : K.X (c.next i) ⧸ (K.d i (c.next i)).hom.range),
      r ^ m • y = 0 → r ^ b • y = 0) (n : ℕ) :
    ((K.homologyReductionTower r i).transitionOfLE (Nat.le_add_right n b)).range =
      (homologyMap (cokernel.π (r ^ n • 𝟙 K)) i).hom.range := by
  let φ := r ^ (n + b) • 𝟙 K
  let ψ := r ^ n • 𝟙 K
  let f := cokernel.map φ ψ (r ^ b • 𝟙 K) (𝟙 K) (by simp [φ, ψ, pow_add, mul_smul])
  have hf : cokernel.π φ ≫ f = cokernel.π ψ := by simp [f]
  rw [K.homologyReductionTower_transitionOfLE _ _ _ f hf]
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_moduleCatKerHomologyClass_cokernel_π_eq φ rfl u
    -- The differential of a lift lies deep in the induced filtration on its image.
    let d := (K.d i (c.next i)).hom
    let dx := d.rangeRestrict x
    have hdx : dx ∈ Ideal.span {r} ^ n • (⊤ : Submodule R d.range) := by
      apply LinearMap.comap_pow_smul_top_le_of_bounded_torsion d.range.injective_subtype
        (LinearMap.exact_subtype_mkQ _) hb
      rw [Submodule.mem_comap, Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff]
      obtain ⟨y, hy⟩ := (cokernel_d_π_f_apply_eq_zero_iff _ _ _ _).mp hx
      exact ⟨y, by simpa [φ, dx, d] using hy⟩
    rw [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff] at hdx
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := hdx
    -- Subtract a multiple of rⁿ to get an actual cycle with the same reduction.
    have hcycle : x - r ^ n • z ∈ d.ker := by
      rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
      exact (congrArg Subtype.val hz).symm
    refine ⟨K.moduleCatKerHomologyClass rfl ⟨_, hcycle⟩, ?_⟩
    refine (homologyMap_moduleCatKerHomologyClass rfl (cokernel.π ψ) _).trans ?_
    refine Eq.trans ?_ (homologyMap_moduleCatKerHomologyClass rfl f _).symm
    apply congrArg ((cokernel ψ).moduleCatKerHomologyClass rfl)
    apply Subtype.ext
    have hzero : (cokernel.π ψ).f i (r ^ n • z) = 0 :=
      (cokernel_π_f_apply_eq_zero_iff _ _ _).mpr ⟨z, by simp [ψ]⟩
    simp only [map_sub, hzero, sub_zero, f, cokernel_map_f_cokernel_π_f_apply, id_f,
      ModuleCat.id_apply]
  · rw [← hf, homologyMap_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- Under the same cokernel bound the tower of homology groups is Mittag-Leffler, even
when the modules at each level are infinite. -/
theorem isMittagLeffler_homologyReductionTower
    (hb : ∀ (m : ℕ) (y : K.X (c.next i) ⧸ (K.d i (c.next i)).hom.range),
      r ^ m • y = 0 → r ^ b • y = 0) :
    (K.homologyReductionTower r i).IsMittagLeffler := by
  let F := K.homologyReductionTower r i
  refine F.isMittagLeffler_iff_ranges.mpr fun n ↦
    ⟨n + b, Nat.le_add_right _ _, fun m hm ↦ le_antisymm (F.range_transitionOfLE_le _ hm) ?_⟩
  rw [K.range_homologyReductionTower_transitionOfLE hb]
  rintro _ ⟨x, rfl⟩
  refine ⟨F.limπ m (K.homologyToLimReduction r i x), ?_⟩
  rw [← LinearMap.comp_apply, F.transitionOfLE_comp_limπ, ModuleTower.limπ_apply]
  exact K.coe_homologyToLimReduction_apply r i x n

/-- Integral homology is dense in the limit for the projection topology whenever
the cokernel of the differential has bounded power torsion. -/
theorem denseRange_homologyToLimReduction
    (hb : ∀ (m : ℕ) (y : K.X (c.next i) ⧸ (K.d i (c.next i)).hom.range),
      r ^ m • y = 0 → r ^ b • y = 0) :
    DenseRange (K.homologyToLimReduction r i) := by
  refine ModuleTower.denseRange_iff.mpr fun x n ↦ ?_
  let F := K.homologyReductionTower r i
  have hx : F.limπ n x ∈ (F.transitionOfLE (Nat.le_add_right n b)).range :=
    ⟨F.limπ (n + b) x, LinearMap.congr_fun (F.transitionOfLE_comp_limπ _) x⟩
  rw [K.range_homologyReductionTower_transitionOfLE hb] at hx
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, by rw [ModuleTower.limπ_apply, coe_homologyToLimReduction_apply]; exact hz⟩

variable (ha : ∀ (m : ℕ) (y : (K.d i (c.next i)).hom.range), r ^ m • y = 0 → r ^ a • y = 0)
include ha

/-- The projection kernels induce precisely the adic topology on integral homology.
No separatedness assumption is needed for this equality of topologies. -/
theorem isInducing_homologyToLimReduction :
    letI := (Ideal.span {r}).adicModuleTopology (K.homology i)
    Topology.IsInducing (K.homologyToLimReduction r i) := by
  let I := Ideal.span {r}
  let := I.adicTopology
  let := I.adicModuleTopology (K.homology i)
  let F := K.homologyReductionTower r i
  let f := K.homologyToLimReduction r i
  have h₁ := I.hasBasis_nhds_zero_adicModule (M := K.homology i)
  have h₂ := F.hasBasis_nhds_zero.comap f
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr (le_antisymm
    ((h₁.le_basis_iff h₂).mpr fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩)
    ((h₂.le_basis_iff h₁).mpr fun n _ ↦ ⟨n + a, trivial, fun x hx ↦ ?_⟩))
  · have h := Submodule.smul_top_le_comap_smul_top (I ^ n) (F.limπ n ∘ₗ f) hx
    rw [Submodule.mem_comap, K.pow_smul_top_homologyReductionTower_eq_bot r i n] at h
    exact h
  · rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, ModuleTower.limπ_apply,
      coe_homologyToLimReduction_apply] at hx
    exact K.ker_homologyMap_cokernel_π_le_pow_smul_top ha n hx

variable (hb : ∀ (m : ℕ) (y : K.X (c.next i) ⧸ (K.d i (c.next i)).hom.range),
  r ^ m • y = 0 → r ^ b • y = 0)

open ModuleTower Opposite

/-- The bound on image torsion kills the kernel of the comparison of towers
after a shift of `a`. Tower index `n` corresponds to exponent `n + 1`. -/
theorem isProZero_kernel_reductionToHomologyReduction :
    (kernel (K.reductionToHomologyReduction r i)).IsProZero := by
  let f := K.reductionToHomologyReduction r i
  refine (kernel f).isProZero_iff_exists_transitionOfLE_eq_zero.mpr fun n ↦
    ⟨n + a, Nat.le_add_right _ _, LinearMap.ext fun x ↦ ?_⟩
  apply (ModuleCat.mono_iff_injective ((kernel.ι f).app (op n))).mp inferInstance
  rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply, app_comp_transitionOfLE,
    LinearMap.comp_apply]
  obtain ⟨y, hy⟩ := quotientsπ_surjective _ _ (n + a) (((kernel.ι f).app (op (n + a))).hom x)
  have hx := (exact_kernel_ι_app f (n + a)).apply_apply_eq_zero x
  rw [← hy, transitionOfLE_quotientsπ, quotientsπ_eq_zero_iff]
  apply K.ker_homologyMap_cokernel_π_le_pow_smul_top ha (n + 1)
  rw [Nat.add_right_comm n 1 a, LinearMap.mem_ker]
  rwa [← hy, reductionToHomologyReduction_app_reductionπ] at hx

omit ha in
include hb in
/-- The bound on cokernel torsion kills the cokernel of the comparison of towers
after a shift of `b`. -/
theorem isProZero_cokernel_reductionToHomologyReduction :
    (cokernel (K.reductionToHomologyReduction r i)).IsProZero := by
  let f := K.reductionToHomologyReduction r i
  refine (cokernel f).isProZero_iff_exists_transitionOfLE_eq_zero.mpr fun n ↦
    ⟨n + b, Nat.le_add_right _ _, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := cokernel_π_app_surjective f (n + b) x
  rw [LinearMap.zero_apply, ← LinearMap.comp_apply, ← app_comp_transitionOfLE,
    LinearMap.comp_apply, exact_cokernel_π_app f n, subsequence_transitionOfLE]
  have h := (K.homologyReductionTower r i).range_transitionOfLE_le
    (Nat.le_add_right (n + 1) b) (Nat.add_right_comm n 1 b).le (LinearMap.mem_range_self _ y)
  rw [K.range_homologyReductionTower_transitionOfLE hb] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨reductionπ (Ideal.span {r}) _ n z,
    (K.reductionToHomologyReduction_app_reductionπ r i n z).trans hz⟩

include hb

/-- Under the two torsion bounds the completion of integral homology maps bijectively
to the limit of homology of reductions, even when the terms are incomplete. -/
theorem adicCompletionToLimReduction_bijective_of_bounded_torsion_range_and_coker :
    Function.Bijective (K.adicCompletionToLimReduction r i) := by
  have h := limMap_bijective_of_proIsomorphism (K.reductionToHomologyReduction r i)
    ⟨K.isProZero_kernel_reductionToHomologyReduction ha,
      K.isProZero_cokernel_reductionToHomologyReduction hb⟩
  -- Identify the comparison on positive coordinates under the two limit equivalences.
  let σ : ℕ →o ℕ := ⟨Nat.succ, @Nat.succ_le_succ⟩
  let e := (K.homologyReductionTower r i).limSubsequenceEquiv σ (fun n ↦ ⟨n, n.le_succ⟩)
  refine (Equiv.comp_bijective _ e.toEquiv).mp ?_
  convert h.comp (limReductionEquiv (Ideal.span {r}) (K.homology i)).symm.bijective using 1
  funext x
  apply Subtype.ext
  funext n
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  have hx := limπ_limReductionEquiv_symm_apply (Ideal.span {r}) (K.homology i) hz.symm
  rw [limπ_apply] at hx
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, e, coe_limSubsequenceEquiv_apply,
    coe_limMap_apply, productMap_apply, hx]
  rw [← limπ_apply, reductionToHomologyReduction_app_reductionπ]
  exact K.limπ_adicCompletionToLimReduction (r := r) i (n := n) hz.symm

/-- Adic precompleteness suffices to lift compatible families of classes under the two
torsion bounds. As in `HomologicalComplex.homologyToLimReduction_surjective`, lift
through the comparison from the adic completion. -/
theorem homologyToLimReduction_surjective_of_bounded_torsion
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i)) :
    Function.Surjective (K.homologyToLimReduction r i) := by
  simpa only [Function.comp_def, adicCompletionToLimReduction_of] using
    (K.adicCompletionToLimReduction_bijective_of_bounded_torsion_range_and_coker ha hb).2.comp
      (AdicCompletion.of_surjective (Ideal.span {r}) (K.homology i))

/-- **Integral control with torsion.** For adically complete homology, reduction is a
linear homeomorphism onto the limit of the homology of the reductions, with its discrete
coordinate topology. Only the outgoing differential enters the two torsion bounds. -/
theorem isHomeomorph_homologyToLimReduction
    [IsAdicComplete (Ideal.span {r}) (K.homology i)] :
    letI := (Ideal.span {r}).adicModuleTopology (K.homology i)
    IsHomeomorph (K.homologyToLimReduction r i) := by
  let := (Ideal.span {r}).adicModuleTopology (K.homology i)
  have := (Ideal.span {r}).t2Space_adicModuleTopology (M := K.homology i)
  exact isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(K.isInducing_homologyToLimReduction ha).isEmbedding,
      K.homologyToLimReduction_surjective_of_bounded_torsion ha hb inferInstance⟩

omit ha hb in
/-- The completeness hypothesis for integral control follows from derived completeness
in the three relevant degrees and bounded power torsion in the incoming cokernel. -/
theorem isAdicComplete_homology_of_bounded_torsion_coker {k : ℕ}
    (hprev : IsDerivedComplete (Ideal.span {r}) (K.X (c.prev i)))
    (hi : IsDerivedComplete (Ideal.span {r}) (K.X i))
    (hnext : IsDerivedComplete (Ideal.span {r}) (K.X (c.next i)))
    (ht : ∀ y : K.X i ⧸ (K.d (c.prev i) i).hom.range, r ^ (k + 1) • y = 0 → r ^ k • y = 0) :
    IsAdicComplete (Ideal.span {r}) (K.homology i) := by
  have hH := (K.sc i).isDerivedComplete_homology hprev hi hnext
  refine hH.isAdicComplete_span_singleton_of_bounded_torsion (k := k) ?_
  let e := K.homologyLinearEquiv (j := i) rfl rfl
  intro x hx
  exact e.symm.smul_eq_zero_of_smul_eq_zero
    (fun y hy ↦ Subtype.ext (ht _ (congrArg Subtype.val hy))) hx

end HomologicalComplex
