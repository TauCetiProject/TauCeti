/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The trace pairing on homogeneous endomorphisms

Let `V = ⨁ᵢ 𝒜 i` be a finite-dimensional vector space with an internal grading. The trace form
`(X, L) ↦ tr (X ∘ L)` pairs endomorphisms of degree `q` with endomorphisms of degree `p`, and when
`p + q = 0` this pairing is perfect: blockwise it is the perfect pairing between
`Hom(𝒜 i, 𝒜 (i + q))` and `Hom(𝒜 (i + q), 𝒜 i)`. In particular the spaces of endomorphisms of
degrees `q` and `p` have the same dimension.

Fix `N` homogeneous of degree `q`. Its commutator `X ↦ N ∘ X - X ∘ N` maps endomorphisms of
degree `p` to endomorphisms of degree `p + q`. For `X` of degree zero the commutators
`X ∘ N - N ∘ X` are the derivatives at the identity of the conjugation action of the
degree-preserving automorphisms on `N`, and they form the tangent space at `N` to its orbit.
Under the trace pairing this tangent space is annihilated exactly by the endomorphisms of the
opposite degree `p` commuting with `N`, because
`tr ((X ∘ N - N ∘ X) ∘ L) = tr (X ∘ (N ∘ L - L ∘ N))`. Consequently these commuting
endomorphisms and the tangent space have complementary dimensions in the space of endomorphisms
of degree `q`.

For the grading of a finite-dimensional complex space by the integers and `q = 1`, these are the
fibrewise statements behind Zelevinsky's description of the variety of commuting pairs of a
raising operator `N` and a lowering operator `L`: over the orbit `O` of `N`, the commuting `L` form
the conormal fibre, of dimension `dim E₊ - dim O`, where `E₊` is the space of raising operators.

## Main definitions

* `LinearMap.homogeneousTracePairing`: the trace pairing between homogeneous endomorphisms of two
  given degrees.
* `LinearMap.IsHomogeneous.ad`: the commutator with a homogeneous endomorphism, as a linear map
  between spaces of homogeneous endomorphisms.

## Main results

* `LinearMap.IsHomogeneous.eq_zero_of_forall_trace_comp_eq_zero`: an endomorphism of degree `p`
  pairing trivially with every endomorphism of degree `q`, where `p + q = 0`, vanishes.
* `LinearMap.isPerfPair_homogeneousTracePairing`: the trace pairing between opposite degrees is
  perfect.
* `LinearMap.finrank_homogeneousSubmodule_eq_of_add_eq_zero`: endomorphisms of opposite degrees
  form spaces of equal dimension.
* `LinearMap.IsHomogeneous.commute_iff_forall_trace_comp_eq_zero`: an endomorphism of the degree
  opposite to that of `N` commutes with `N` exactly when it annihilates every `X ∘ N - N ∘ X`
  with `X` of degree zero.
* `LinearMap.IsHomogeneous.finrank_range_ad_add_finrank_ker_ad`: the dimensions of the tangent
  space and of the centralizer of `N` in the opposite degree add up to the dimension of the space
  of endomorphisms of the degree of `N`.
* `LinearMap.IsHomogeneous.finrank_ker_ad_add_finrank_homogeneousSubmodule`: the same count,
  rewritten with the degree-zero centralizer of `N` in place of the tangent space.

## References

* A. V. Zelevinskii, *p-adic analog of the Kazhdan–Lusztig hypothesis*, Funktsional. Anal. i
  Prilozhen. 15:2 (1981), 9–21, §4.3 and Proposition 4.4.
* C. Mœglin, J.-L. Waldspurger, *Sur l'involution de Zelevinski*, J. reine angew. Math. 372
  (1986), 136–177, §II.6.
-/

public section

open Module

namespace LinearMap

section Commutator

variable {R M ι σ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommSemigroup ι]
  [SetLike σ M] [AddSubgroupClass σ M]

/-- The commutator `N ∘ X - X ∘ N` of endomorphisms of degrees `q` and `p` has degree `p + q`. -/
theorem IsHomogeneous.comp_sub_comp {𝒜 : ι → σ} {N X : Module.End R M} {p q : ι}
    (hN : IsHomogeneous N 𝒜 𝒜 q) (hX : IsHomogeneous X 𝒜 𝒜 p) :
    IsHomogeneous (N ∘ₗ X - X ∘ₗ N) 𝒜 𝒜 (p + q) :=
  (hN.comp hX).sub (add_comm q p ▸ hX.comp hN)

end Commutator

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommMonoid ι]
  {𝒜 : ι → Submodule K V}

/-- An endomorphism `L` of degree `p` of an internally graded finite-dimensional vector space with
`tr (X ∘ L) = 0` for every endomorphism `X` of the opposite degree `q` is zero. -/
theorem IsHomogeneous.eq_zero_of_forall_trace_comp_eq_zero [FiniteDimensional K V] [DecidableEq ι]
    (h𝒜 : DirectSum.IsInternal 𝒜) {L : Module.End K V} {p q : ι} (hpq : p + q = 0)
    (hL : IsHomogeneous L 𝒜 𝒜 p)
    (h : ∀ X : Module.End K V, IsHomogeneous X 𝒜 𝒜 q → trace K V (X ∘ₗ L) = 0) : L = 0 := by
  by_contra hne
  -- `L` moves some homogeneous vector `v` of degree `a` to a nonzero vector of degree `a + p`.
  obtain ⟨a, v, hv, hLv⟩ : ∃ a, ∃ v ∈ 𝒜 a, L v ≠ 0 := by
    by_contra! H
    refine hne (ker_eq_top.mp (top_le_iff.mp ?_))
    rw [← h𝒜.submodule_iSup_eq_top]
    exact iSup_le fun a v hv ↦ H a v hv
  -- A functional `f` detecting `L v` and killing every other piece gives the rank-one map
  -- `X = f(·) • v` of degree `q` with `tr (X ∘ L) = f (L v) ≠ 0`.
  have hLvW : L v ∉ ⨆ (b) (_ : b ≠ a + p), 𝒜 b := fun hmem ↦
    hLv (Submodule.disjoint_def.mp (h𝒜.submodule_iSupIndep (a + p)) _ (hL.map_mem hv) hmem)
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hLvW inferInstance
  have hX : IsHomogeneous (f.smulRight v) 𝒜 𝒜 q := by
    refine isHomogeneous_def.mpr fun b w hw ↦ ?_
    by_cases hb : b = a + p
    · subst hb
      rw [add_assoc, hpq, add_zero, smulRight_apply]
      exact Submodule.smul_mem _ _ hv
    · rw [smulRight_apply, (Submodule.eq_bot_iff _).mp hfW (f w) (Submodule.mem_map_of_mem
        (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb hw))), zero_smul]
      exact zero_mem _
  have hcomp : f.smulRight v ∘ₗ L = (f ∘ₗ L).smulRight v := by
    ext
    simp
  exact hf (by simpa [hcomp] using h _ hX)

variable (𝒜) in
/-- The trace pairing `(X, L) ↦ tr (X ∘ L)` between the endomorphisms of degree `q` and those of
degree `p`. -/
noncomputable def homogeneousTracePairing (q p : ι) :
    homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 q →ₗ[K]
      homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p →ₗ[K] K :=
  ((LinearMap.mul K (Module.End K V)).compr₂ (trace K V)).compl₁₂
    (Submodule.subtype _) (Submodule.subtype _)

@[simp]
theorem homogeneousTracePairing_apply {q p : ι}
    (X : homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 q)
    (L : homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p) :
    homogeneousTracePairing 𝒜 q p X L = trace K V ((X : Module.End K V) ∘ₗ L) :=
  (rfl)

/-- The trace pairing between endomorphisms of opposite degrees is perfect. -/
theorem isPerfPair_homogeneousTracePairing [FiniteDimensional K V] [DecidableEq ι]
    (h𝒜 : DirectSum.IsInternal 𝒜) {p q : ι} (hpq : p + q = 0) :
    (homogeneousTracePairing 𝒜 q p).IsPerfPair := by
  refine .of_injective ?_ ?_
  · refine (injective_iff_map_eq_zero _).mpr fun X hX ↦ Subtype.ext ?_
    refine (mem_homogeneousSubmodule.mp X.property).eq_zero_of_forall_trace_comp_eq_zero h𝒜
      (by rwa [add_comm]) fun L hL ↦ ?_
    rw [trace_comp_comm']
    simpa using LinearMap.congr_fun hX ⟨L, mem_homogeneousSubmodule.mpr hL⟩
  · refine (injective_iff_map_eq_zero _).mpr fun L hL ↦ Subtype.ext ?_
    refine (mem_homogeneousSubmodule.mp L.property).eq_zero_of_forall_trace_comp_eq_zero h𝒜 hpq
      fun X hX ↦ ?_
    simpa using LinearMap.congr_fun hL ⟨X, mem_homogeneousSubmodule.mpr hX⟩

/-- Endomorphisms of opposite degrees form spaces of equal dimension. -/
theorem finrank_homogeneousSubmodule_eq_of_add_eq_zero [FiniteDimensional K V] [DecidableEq ι]
    (h𝒜 : DirectSum.IsInternal 𝒜) {p q : ι} (hpq : p + q = 0) :
    finrank K (homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 q) =
      finrank K (homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p) :=
  have := isPerfPair_homogeneousTracePairing h𝒜 hpq
  finrank_of_isPerfPair (homogeneousTracePairing 𝒜 q p)

/-- For `N` of degree `q`, the commutator `X ↦ N ∘ X - X ∘ N` as a linear map from the
endomorphisms of degree `p` to those of degree `r = p + q`. -/
noncomputable def IsHomogeneous.ad {N : Module.End K V} {q : ι} (hN : IsHomogeneous N 𝒜 𝒜 q)
    {p r : ι} (hr : p + q = r) :
    homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p →ₗ[K]
      homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 r :=
  (LinearMap.mulLeft K N - LinearMap.mulRight K N).restrict fun _ hX ↦
    mem_homogeneousSubmodule.mpr (hr ▸ hN.comp_sub_comp (mem_homogeneousSubmodule.mp hX))

@[simp]
theorem IsHomogeneous.coe_ad_apply {N : Module.End K V} {q : ι} (hN : IsHomogeneous N 𝒜 𝒜 q)
    {p r : ι} (hr : p + q = r) (X : homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p) :
    (hN.ad hr X : Module.End K V) = N ∘ₗ X - X ∘ₗ N :=
  (rfl)

/-- An endomorphism lies in the kernel of `IsHomogeneous.ad` for `N` exactly when it commutes
with `N`. -/
theorem IsHomogeneous.mem_ker_ad_iff {N : Module.End K V} {q : ι} (hN : IsHomogeneous N 𝒜 𝒜 q)
    {p r : ι} (hr : p + q = r) {X : homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 p} :
    X ∈ ker (hN.ad hr) ↔ Commute N X := by
  rw [mem_ker, ← Submodule.coe_eq_zero, coe_ad_apply, sub_eq_zero, Commute, SemiconjBy,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp]

/-- The tangent annihilator is the commuting fibre: an endomorphism `L` of degree `p`, opposite
to the degree `q` of `N`, commutes with `N` exactly when `tr ((X ∘ N - N ∘ X) ∘ L) = 0` for every
endomorphism `X` of degree zero. -/
theorem IsHomogeneous.commute_iff_forall_trace_comp_eq_zero [FiniteDimensional K V]
    [DecidableEq ι] (h𝒜 : DirectSum.IsInternal 𝒜) {N L : Module.End K V} {p q : ι}
    (hpq : p + q = 0) (hN : IsHomogeneous N 𝒜 𝒜 q) (hL : IsHomogeneous L 𝒜 𝒜 p) :
    Commute N L ↔
      ∀ X : Module.End K V, IsHomogeneous X 𝒜 𝒜 0 → trace K V ((X ∘ₗ N - N ∘ₗ X) ∘ₗ L) = 0 := by
  have key (X : Module.End K V) :
      trace K V ((X ∘ₗ N - N ∘ₗ X) ∘ₗ L) = trace K V (X ∘ₗ (N ∘ₗ L - L ∘ₗ N)) := by
    simp only [sub_comp, comp_sub, map_sub, comp_assoc, trace_comp_cycle X N L]
  have hcomm : Commute N L ↔ N ∘ₗ L - L ∘ₗ N = 0 := by
    rw [sub_eq_zero, Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  simp only [key, hcomm]
  refine ⟨fun h X _ ↦ by rw [h, comp_zero, map_zero], fun h ↦ ?_⟩
  exact (hpq ▸ hN.comp_sub_comp hL).eq_zero_of_forall_trace_comp_eq_zero h𝒜 (add_zero 0) h

/-- For `N` of degree `q` and `p + q = 0`, the tangent space `{N ∘ X - X ∘ N | X of degree 0}` and
the space of endomorphisms of degree `p` commuting with `N` have complementary dimensions in the
space of endomorphisms of degree `q`. -/
theorem IsHomogeneous.finrank_range_ad_add_finrank_ker_ad [FiniteDimensional K V]
    [DecidableEq ι] (h𝒜 : DirectSum.IsInternal 𝒜) {N : Module.End K V} {p q : ι}
    (hpq : p + q = 0) (hN : IsHomogeneous N 𝒜 𝒜 q) :
    finrank K (range (hN.ad (zero_add q))) + finrank K (ker (hN.ad hpq)) =
      finrank K (homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 q) := by
  have := isPerfPair_homogeneousTracePairing h𝒜 hpq
  set e := (homogeneousTracePairing 𝒜 q p).flip.toPerfPair
  -- Under the perfect pairing, the commuting fibre is the annihilator of the tangent space.
  have hker :
      ker (hN.ad hpq) = (range (hN.ad (zero_add q))).dualAnnihilator.comap e.toLinearMap := by
    ext L
    rw [hN.mem_ker_ad_iff, hN.commute_iff_forall_trace_comp_eq_zero h𝒜 hpq
      (mem_homogeneousSubmodule.mp L.property), Submodule.mem_comap,
      Submodule.mem_dualAnnihilator]
    simp only [mem_range, forall_exists_index, forall_apply_eq_imp_iff, LinearEquiv.coe_coe]
    refine ⟨fun h X ↦ ?_, fun h X hX ↦ ?_⟩
    · have := h _ (mem_homogeneousSubmodule.mp X.property)
      rw [← neg_sub, neg_comp, map_neg, neg_eq_zero] at this
      simpa [e] using this
    · have := h ⟨X, mem_homogeneousSubmodule.mpr hX⟩
      simp only [e, toPerfPair_apply, flip_apply, homogeneousTracePairing_apply,
        coe_ad_apply] at this
      rwa [← neg_sub, neg_comp, map_neg, neg_eq_zero]
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq]

/-- For `N` of degree `q` and `p + q = 0`, write `E_r` for the space of endomorphisms of degree `r`
and `Z_r` for its subspace of endomorphisms commuting with `N`. Then
`dim Z₀ + dim E_q = dim E₀ + dim Z_p`. -/
theorem IsHomogeneous.finrank_ker_ad_add_finrank_homogeneousSubmodule [FiniteDimensional K V]
    [DecidableEq ι] (h𝒜 : DirectSum.IsInternal 𝒜) {N : Module.End K V} {p q : ι}
    (hpq : p + q = 0) (hN : IsHomogeneous N 𝒜 𝒜 q) :
    finrank K (ker (hN.ad (zero_add q))) +
        finrank K (homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 q) =
      finrank K (homogeneousSubmodule (R := K) (S := K) 𝒜 𝒜 0) + finrank K (ker (hN.ad hpq)) := by
  rw [← hN.finrank_range_ad_add_finrank_ker_ad h𝒜 hpq, ← add_assoc, add_comm (finrank K (ker _)),
    finrank_range_add_finrank_ker]

end LinearMap
