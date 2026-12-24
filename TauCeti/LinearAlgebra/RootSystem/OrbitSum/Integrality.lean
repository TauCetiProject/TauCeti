/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom

/-!
# Integrality of sums over the orbits of simple roots

Let `σ` be an automorphism of a finite root pairing over an ordered field `K` which permutes the
simple roots `αᵢ` of a base, and let `J` be a `σ`-stable set of simple roots. In the weight space
`V`, consider the subgroup `ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ`. It is the kernel of the map from `V`
to the `σ`-coinvariants of the quotient of `V` by the root lattice and by the roots of `J`.

A combination `∑ᵢ eᵢ αᵢ` of the simple roots lies in this subgroup exactly when, for every `i ∉ J`,
the sum of the numbers `eⱼ` over the `σ`-orbit of `i` is an integer. For the coroots of a reductive
group over a local field and the action of Frobenius, this is the integrality condition satisfied by
the Newton points.

## Main definitions

* `RootPairing.displacementSubgroup`: the subgroup `ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ`.

## Main results

* `RootPairing.Base.sum_smul_root_mem_displacementSubgroup_iff`: the criterion by orbit sums.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, Lemma 2.5.
-/

public section

open Finset Submodule

namespace RootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The subgroup `ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ` of the weight space `V`. -/
noncomputable def displacementSubgroup (P : RootPairing ι K M N) (σ : P.Aut) (J : Set ι) :
    AddSubgroup M :=
  (P.rootSpan ℤ).toAddSubgroup ⊔
    ((LinearMap.id - DistribSMul.toLinearMap K M σ).range.toAddSubgroup ⊔
      (span K (P.root '' J)).toAddSubgroup)

variable {P : RootPairing ι K M N} {σ : P.Aut} {J : Set ι}

/-- An element of the displacement subgroup is `q + ((v - σ v) + s)` with `q` in the root lattice
and `s` in the span of the roots of `J`. -/
theorem mem_displacementSubgroup {x : M} :
    x ∈ P.displacementSubgroup σ J ↔
      ∃ q ∈ P.rootSpan ℤ, ∃ v, ∃ s ∈ span K (P.root '' J), q + ((v - σ • v) + s) = x := by
  simp [displacementSubgroup, AddSubgroup.mem_sup]

/-- The displacement subgroup contains the root lattice. -/
theorem mem_displacementSubgroup_of_mem_rootSpan {x : M} (hx : x ∈ P.rootSpan ℤ) :
    x ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨x, hx, 0, 0, zero_mem _, by simp⟩

/-- The displacement subgroup contains the span of the roots of `J`. -/
theorem mem_displacementSubgroup_of_mem_span {x : M} (hx : x ∈ span K (P.root '' J)) :
    x ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨0, zero_mem _, 0, x, hx, by simp⟩

/-- The displacement subgroup contains the differences `v - σ v`. -/
theorem sub_smul_mem_displacementSubgroup (v : M) :
    v - σ • v ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨0, zero_mem _, v, 0, zero_mem _, by simp⟩

/-- Two roots in the same `σ`-orbit agree modulo the displacement subgroup, also after multiplying
both by a scalar. -/
theorem smul_root_sub_smul_root_mem_displacementSubgroup [Finite ι] {i j : ι}
    (h : j ∈ P.orbitIndices σ i) (a : K) :
    a • P.root i - a • P.root j ∈ P.displacementSubgroup σ J := by
  obtain ⟨m, rfl⟩ := mem_orbitIndices_iff_exists_pow.mp h
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← sub_add_sub_cancel _ (a • P.root ((σ.indexEquiv ^ m) i)), pow_succ', Equiv.Perm.mul_apply]
    refine add_mem ih ?_
    rw [Equiv.root_indexEquiv_eq_smul, ← smul_comm σ a]
    exact sub_smul_mem_displacementSubgroup _

variable [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] {b : P.Base}

/-- For numbers `cᵢ` constant along the `σ`-orbits of simple roots, there is a `σ`-invariant linear
form on the weight space with value `cᵢ` at each simple root `αᵢ`. -/
private theorem exists_linearMap_root_eq (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    {c : ι → K} (hc : ∀ i, c (σ.indexEquiv i) = c i) :
    ∃ φ : M →ₗ[K] K, (∀ v, φ (σ • v) = φ v) ∧ ∀ i ∈ b.support, φ (P.root i) = c i := by
  have := Fintype.ofFinite ι
  obtain ⟨y, hy⟩ := b.exists_forall_root'_eq c
  -- The weight space is the sum of the root span and the radical of the invariant form, and both
  -- are stable under `σ`.
  have hcompl := P.isCompl_rootSpan_ker_rootForm
  let p := (P.rootSpan K).projection _ hcompl
  have hroot {i : ι} (hi : i ∈ b.support) : P.toLinearMap.flip y (P.root i) = c i := hy i hi
  refine ⟨P.toLinearMap.flip y ∘ₗ p, fun v ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨v₁, v₀, h₁, h₀, rfl⟩ := codisjoint_iff_exists_add_eq.mp hcompl.codisjoint v
    have h₁' : σ • v₁ ∈ P.rootSpan K := by
      refine (span_le (p := (P.rootSpan K).comap (DistribSMul.toLinearMap K M σ))).mpr ?_ h₁
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨σ.indexEquiv i, Equiv.root_indexEquiv_eq_smul _ i σ⟩
    have h₀' : σ • v₀ ∈ LinearMap.ker P.RootForm := by
      refine LinearMap.ext fun z ↦ ?_
      have h := Hom.rootForm_weightMap σ.toHom v₀ (σ⁻¹ • z)
      rw [LinearMap.mem_ker.mp h₀] at h
      exact (congrArg _ (smul_inv_smul σ z).symm).trans h
    rw [smul_add, LinearMap.comp_apply, LinearMap.comp_apply, map_add p, map_add p,
      projection_apply_of_mem_left hcompl h₁, projection_apply_of_mem_left hcompl h₁',
      projection_apply_of_mem_right hcompl h₀, projection_apply_of_mem_right hcompl h₀',
      add_zero, add_zero]
    rw [← b.span_root_support] at h₁
    refine LinearMap.eqOn_span (f := P.toLinearMap.flip y ∘ₗ DistribSMul.toLinearMap K M σ)
      (g := P.toLinearMap.flip y) (Set.forall_mem_image.mpr fun i hi ↦ ?_) h₁
    rw [LinearMap.comp_apply, DistribSMul.toLinearMap_apply, ← Equiv.root_indexEquiv_eq_smul,
      hroot (hσ i hi), hroot hi, hc]
  · rw [LinearMap.comp_apply, projection_apply_of_mem_left hcompl (subset_span ⟨i, rfl⟩), hroot hi]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A `σ`-stable set of indices contains both or neither of two indices in the same orbit. -/
private theorem mem_iff_of_mem_orbitIndices (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J) {i j : ι}
    (h : j ∈ P.orbitIndices σ i) : j ∈ J ↔ i ∈ J :=
  Iff.of_eq (Equiv.Perm.SameCycle.apply_eq_of_apply_eq (mem_orbitIndices.mp h) (f := (· ∈ J))
    fun z ↦ propext (hJσ z)).symm

/-- The orbit sums of an element of the displacement subgroup are integers. -/
private theorem exists_sum_orbitIndices_eq (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    (hJ : J ⊆ b.support) (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J) {e : ι → K}
    (h : ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J) {i : ι}
    (hi : i ∈ b.support) (hiJ : i ∉ J) : ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n := by
  classical
  -- Apply a `σ`-invariant linear form which is `1` on the orbit of `αᵢ` and `0` elsewhere.
  obtain ⟨φ, hφσ, hφ⟩ := exists_linearMap_root_eq hσ
    (c := fun j ↦ if j ∈ P.orbitIndices σ i then 1 else 0) fun j ↦ by
      simp only [indexEquiv_mem_orbitIndices_iff]
  obtain ⟨q, hq, v, s, hs, hsum⟩ := mem_displacementSubgroup.mp h
  have hs0 : φ s = 0 := by
    refine (span_le (p := LinearMap.ker φ)).mpr (Set.forall_mem_image.mpr fun j hj ↦ ?_) hs
    exact (hφ j (hJ hj)).trans
      (ite_eq_right fun hji ↦ hiJ ((mem_iff_of_mem_orbitIndices hJσ hji).mp hj))
  have hqint : φ q ∈ (Int.castAddHom K).range := by
    rw [rootSpan, ← b.span_int_root_support] at hq
    refine (span_le (p := AddSubgroup.toIntSubmodule
      ((Int.castAddHom K).range.comap φ.toAddMonoidHom))).mpr ?_ hq
    refine Set.forall_mem_image.mpr fun j hj ↦ ?_
    refine ⟨if j ∈ P.orbitIndices σ i then 1 else 0, ?_⟩
    simpa using (hφ j hj).symm
  obtain ⟨n, hn⟩ := hqint
  refine ⟨n, ?_⟩
  have h1 := congrArg φ hsum
  rw [map_add, map_add, map_sub, hφσ, sub_self, zero_add, hs0, add_zero, map_sum] at h1
  rw [← Int.coe_castAddHom, hn, h1,
    ← Finset.sum_subset (Base.orbitIndices_subset_support b hσ hi)]
  · exact sum_congr rfl fun j hj ↦ by
      simp [hφ j (Base.orbitIndices_subset_support b hσ hi hj), mem_orbitIndices.mp hj]
  · exact fun j hj hji ↦ by simp [hφ j hj, mem_orbitIndices.not.mp hji]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A combination of simple roots with integral orbit sums lies in the displacement subgroup. -/
private theorem sum_smul_root_mem_displacementSubgroup
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J)
    {e : ι → K}
    (h : ∀ i ∈ b.support, i ∉ J → ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n) :
    ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J := by
  classical
  -- Replace every simple root by a representative `r` of its orbit.
  have hchoose {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s = t) :
      hs.choose = ht.choose := by
    subst hst
    rfl
  let r (i : ι) : ι := (P.orbitIndices_nonempty σ i).choose
  have hr (i : ι) : r i ∈ P.orbitIndices σ i := (P.orbitIndices_nonempty σ i).choose_spec
  have hfib {i j : ι} : r j = r i ↔ j ∈ P.orbitIndices σ i := by
    refine ⟨fun h ↦ ?_, fun h ↦ hchoose _ _ (orbitIndices_eq_of_mem h)⟩
    rw [← orbitIndices_eq_of_mem (hr i), ← h, orbitIndices_eq_of_mem (hr j)]
    exact P.self_mem_orbitIndices σ j
  have hsplit : ∑ i ∈ b.support, e i • P.root i =
      ∑ i ∈ b.support, (e i • P.root i - e i • P.root (r i)) +
        ∑ i ∈ b.support, e i • P.root (r i) := by
    simp
  rw [hsplit]
  refine add_mem (sum_mem fun i _ ↦ smul_root_sub_smul_root_mem_displacementSubgroup (hr i) _) ?_
  rw [← sum_fiberwise_of_maps_to (g := r) (t := b.support.image r) fun i hi ↦
    mem_image_of_mem r hi]
  refine sum_mem fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  have hfilter : b.support.filter (r · = r i) = P.orbitIndices σ i := by
    ext j
    rw [mem_filter, hfib, and_iff_right_iff_imp]
    exact fun h ↦ Base.orbitIndices_subset_support b hσ hi h
  rw [sum_congr hfilter fun j hj ↦ by rw [hfib.mpr hj], ← sum_smul]
  by_cases hiJ : i ∈ J
  · exact mem_displacementSubgroup_of_mem_span
      (smul_mem _ _ (subset_span ⟨r i, (mem_iff_of_mem_orbitIndices hJσ (hr i)).mpr hiJ, rfl⟩))
  · obtain ⟨n, hn⟩ := h i hi hiJ
    rw [hn, Int.cast_smul_eq_zsmul]
    exact mem_displacementSubgroup_of_mem_rootSpan
      (smul_mem _ _ (subset_span ⟨r i, rfl⟩))

/-- **Integrality by orbit sums.** Let `σ` permute the simple roots and let `J` be a `σ`-stable set
of simple roots. A combination `∑ᵢ eᵢ αᵢ` of the simple roots lies in
`ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ` exactly when, for every simple root `αᵢ` outside `J`, the sum of
the coefficients `eⱼ` over the `σ`-orbit of `i` is an integer. -/
theorem Base.sum_smul_root_mem_displacementSubgroup_iff
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) (hJ : J ⊆ b.support)
    (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J) (e : ι → K) :
    ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J ↔
      ∀ i ∈ b.support, i ∉ J → ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n :=
  ⟨fun h _ hi hiJ ↦ exists_sum_orbitIndices_eq hσ hJ hJσ h hi hiJ,
    sum_smul_root_mem_displacementSubgroup hσ hJσ⟩

end RootPairing
