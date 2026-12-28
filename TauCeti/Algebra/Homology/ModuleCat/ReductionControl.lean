/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.AdicCompletion
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Topology
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
import TauCeti.Algebra.Homology.ModuleCat.Cokernel
import TauCeti.LinearAlgebra.Exact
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
  (K : HomologicalComplex (ModuleCat.{v} R) c) (r : R) (i : ι)

/-- The entire homology of a reduction is killed by the defining ideal, including
classes that do not lift to integral homology. -/
theorem pow_smul_top_homologyReductionTower_eq_bot (n : ℕ) :
    Ideal.span {r} ^ n •
      (⊤ : Submodule R ((K.homologyReductionTower r i).obj (Opposite.op n))) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
  refine ((cokernel (r ^ n • 𝟙 K)).forall_smul_homology_eq_zero_iff
    (n := i) rfl rfl (r ^ n)).mpr ?_
  intro z _
  obtain ⟨x, rfl⟩ := cokernel_π_f_surjective _ i z
  refine ⟨0, ?_⟩
  rw [map_zero, eq_comm, ← map_smul, cokernel_π_f_apply_eq_zero_iff]
  exact ⟨x, by simp⟩

variable {r i} {a b : ℕ}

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
  let t := Submodule.inclusion (K.range_d_le_ker_d i (c.prev i) (c.next i))
    ⟨_, LinearMap.mem_range_self _ e⟩
  have ht : K.moduleCatKerHomologyClass (n := i) rfl t = 0 :=
    (K.exact_inclusion_moduleCatKerHomologyClass rfl rfl t).mpr ⟨_, rfl⟩
  have hz : (z - t).val ∈ LinearMap.range (φ.f i).hom := he
  let d := (K.d i (c.next i)).hom
  have hsub := LinearMap.comap_pow_smul_top_le_of_bounded_torsion
    d.ker.injective_subtype d.exact_subtype_ker_map.rangeRestrict ha n
  rw [← sub_zero (K.moduleCatKerHomologyClass _ z), ← ht, ← map_sub]
  apply Submodule.smul_top_le_comap_smul_top _ (K.moduleCatKerHomologyClass rfl)
  apply hsub
  rw [Submodule.mem_comap, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  obtain ⟨y, hy⟩ := hz
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨y, trivial, by simpa [φ] using hy⟩

variable (r i)

/-- The composite transition between any two exponents is induced by the quotient map
between the two complexes. -/
theorem homologyReductionTower_transitionOfLE {n m : ℕ} (h : n ≤ m)
    (f : cokernel (r ^ m • 𝟙 K) ⟶ cokernel (r ^ n • 𝟙 K))
    (hf : cokernel.π (r ^ m • 𝟙 K) ≫ f = cokernel.π (r ^ n • 𝟙 K)) :
    (K.homologyReductionTower r i).transitionOfLE h = (homologyMap f i).hom := by
  induction h with
  | refl =>
    have : f = 𝟙 _ := (cancel_epi (cokernel.π _)).mp (by rw [hf, Category.comp_id])
    rw [this, homologyMap_id, ModuleCat.hom_id, ModuleTower.transitionOfLE_refl]
    rfl
  | @step m h ih =>
    let g := cokernel.map (r ^ m • 𝟙 K) (r ^ n • 𝟙 K) (r ^ (m - n) • 𝟙 K) (𝟙 K)
      (by simp [← mul_smul, ← pow_add, Nat.add_sub_of_le h])
    have hg : cokernel.π _ ≫ g = cokernel.π (r ^ n • 𝟙 K) := by simp [g]
    have : f = K.reductionSucc r m ≫ g := (cancel_epi (cokernel.π _)).mp
      (by rw [hf, ← Category.assoc, π_reductionSucc, hg])
    rw [this, homologyMap_comp, ModuleCat.hom_comp, ← ih g hg,
      ← homologyReductionTower_transition, ← ModuleTower.transitionOfLE_succ]
    exact ((K.homologyReductionTower r i).transitionOfLE_comp_transitionOfLE h
      (Nat.le_succ m)).symm

variable {r i}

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
      rw [Submodule.mem_comap, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      obtain ⟨y, hy⟩ := (cokernel_d_π_f_apply_eq_zero_iff _ _ _ _).mp hx
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨y, trivial, by simpa [φ, dx, d] using hy⟩
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hdx
    obtain ⟨⟨_, z, rfl⟩, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hdx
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
include hb

/-- Adic precompleteness suffices to lift compatible families of classes. The lifts at
the individual levels need only agree one fixed shift further down the tower. -/
theorem homologyToLimReduction_surjective_of_bounded_torsion
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i)) :
    Function.Surjective (K.homologyToLimReduction r i) := by
  intro x
  let F := K.homologyReductionTower r i
  let f := K.homologyToLimReduction r i
  choose z hz using ModuleTower.denseRange_iff.mp (K.denseRange_homologyToLimReduction hb) x
  have hle (m n : ℕ) (h : m ≤ n) : F.limπ m (f (z n)) = F.limπ m x := by
    rw [← F.transitionOfLE_comp_limπ h, LinearMap.comp_apply, LinearMap.comp_apply, hz]
  -- The shifted sequence of lifts is Cauchy in the intrinsic filtration.
  have hc : AdicCompletion.IsAdicCauchy (Ideal.span {r}) (K.homology i) (fun n ↦ z (n + a)) := by
    intro m n h
    rw [SModEq.sub_mem]
    apply K.ker_homologyMap_cokernel_π_le_pow_smul_top ha m
    rw [LinearMap.sub_mem_ker_iff]
    have he := (hz (m + a)).trans (hle _ _ (Nat.add_le_add_right h a)).symm
    simp only [ModuleTower.limπ_apply, f, coe_homologyToLimReduction_apply] at he
    exact he
  obtain ⟨y, hy⟩ := hi.prec' _ hc
  refine ⟨y, F.lim_ext fun n ↦ Eq.trans ?_ (hle n _ (Nat.le_add_right n a))⟩
  have h := Submodule.smul_top_le_comap_smul_top _ (F.limπ n ∘ₗ f) (SModEq.sub_mem.mp (hy n))
  rw [Submodule.mem_comap, K.pow_smul_top_homologyReductionTower_eq_bot r i n,
    Submodule.mem_bot, map_sub, sub_eq_zero] at h
  exact h.symm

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
  apply e.injective
  rw [map_smul, map_zero]
  apply Subtype.ext
  exact ht _ (congrArg Subtype.val (by rw [← map_smul, hx, map_zero] :
    r ^ (k + 1) • e x = 0))

end HomologicalComplex
