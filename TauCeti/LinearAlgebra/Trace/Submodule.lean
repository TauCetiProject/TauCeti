/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Exact
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Submodule.InfSup
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Traces on spanning and complementary invariant submodules

When two invariant subspaces span a finite-dimensional vector space, the sum of the traces
on them is the ambient trace plus the trace on their intersection, and an endomorphism that acts as
the identity on one member of a spanning family of subspaces and as zero on all others has trace
equal to that member's dimension.

Over any commutative ring `R`, an endomorphism that acts as a scalar on each member of a finite
decomposition into finite free submodules has as its trace the sum of these scalars, weighted by the
ranks, and
when two finite free invariant submodules are complementary, the ambient trace is the sum of the
traces on the two summands; over an integral domain `R`, on a rank-one invariant line `R ∙ v`
(`v ≠ 0`) in a torsion-free module, the trace is the eigenvalue on `v`. The same holds for an
endomorphism of a finite free module that takes values in the line `R ∙ v` through an eigenvector.

An endomorphism that maps each member of a direct sum decomposition into a different member has
trace zero. This holds over any commutative semiring, and the summands need not be free.
-/

public section

namespace LinearMap

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Trace of a projection onto one summand of a spanning family.** If a family of subspaces
`W i` spans a finite-dimensional vector space `V` and an endomorphism `f` acts as the identity on
`W q` and as `0` on `W i` for every `i ≠ q`, then `f` is a projection onto `W q`, so its trace is
`Module.finrank K (W q)`. -/
theorem trace_eq_finrank_of_iSup_eq_top {ι : Type*} {W : ι → Submodule K V} {f : V →ₗ[K] V}
    (q : ι) (hspan : ⨆ i, W i = ⊤)
    (hq : ∀ x ∈ W q, f x = x) (hzero : ∀ i ≠ q, ∀ x ∈ W i, f x = 0) :
    trace K V f = (Module.finrank K (W q) : K) := by
  have hle : (⊤ : Submodule K V) ≤ (W q).comap f := by
    rw [← hspan]
    refine iSup_le fun i x hx ↦ ?_
    by_cases hi : i = q
    · subst hi
      rw [Submodule.mem_comap, hq x hx]
      exact hx
    · rw [Submodule.mem_comap, hzero i hi x hx]
      exact zero_mem _
  exact LinearMap.IsProj.trace (p := W q) ⟨fun _ ↦ hle Submodule.mem_top, hq⟩

/-- **Inclusion-exclusion for traces.** If two invariant subspaces span the whole space,
the sum of their traces equals the ambient trace plus the trace on their intersection. -/
theorem trace_restrict_add_trace_restrict_eq_trace_add_trace_restrict_inf
    {A B : Submodule K V} (hAB : Codisjoint A B) (f : V →ₗ[K] V)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    trace K A (f.restrict hA) + trace K B (f.restrict hB) =
      trace K V f + trace K (A ⊓ B : Submodule K V)
        (f.restrict fun x hx ↦ ⟨hA x hx.1, hB x hx.2⟩) := by
  have h := trace_eq_add_of_exact (Submodule.infToProd_injective A B)
    (Submodule.prodSub_surjective_of_sup_eq_top A B (codisjoint_iff.mp hAB))
    (Submodule.exact_infToProd_prodSub A B)
    (f := prodMap (f.restrict hA) (f.restrict hB))
    (fN := f.restrict fun x hx ↦ ⟨hA x hx.1, hB x hx.2⟩) (fQ := f)
    (by ext x <;> simp [LinearMap.restrict])
    (by ext x <;> simp [LinearMap.restrict])
  rw [trace_prodMap'] at h
  exact h.trans (add_comm _ _)

end Field

/-- **The trace of an endomorphism which is a scalar on each member of a decomposition.** Let a
module `M` be the internal direct sum of finite free submodules `W i`, only finitely many of them
nonzero, and let `f` act on `W i` as the scalar `a i`. Then the trace of `f` is the sum of the
products `finrank (W i) * a i`. The sum can be taken over any finite set which contains every `i`
with `W i ≠ ⊥` and `a i ≠ 0`. -/
theorem trace_eq_sum_finrank_mul_of_isInternal
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
    {W : ι → Submodule R M} [∀ i, Module.Free R (W i)] [∀ i, Module.Finite R (W i)]
    (h : DirectSum.IsInternal W) (hfin : {i | W i ≠ ⊥}.Finite) {f : M →ₗ[R] M} {a : ι → R}
    (hf : ∀ i, ∀ x ∈ W i, f x = a i • x) {s : Finset ι} (hs : ∀ i, W i ≠ ⊥ → a i ≠ 0 → i ∈ s) :
    trace R M f = ∑ i ∈ s, (Module.finrank R (W i) : R) * a i := by
  nontriviality R
  have hmaps (i) : Set.MapsTo f (W i) (W i) := fun x hx ↦ by
    rw [hf i x hx]; exact (W i).smul_mem _ hx
  have hterm (i) : trace R (W i) (f.restrict (hmaps i)) = Module.finrank R (W i) * a i := by
    have : f.restrict (hmaps i) = a i • id :=
      ext fun x ↦ Subtype.ext (hf i x x.property)
    rw [this, map_smul, trace_id, smul_eq_mul, mul_comm]
  rw [trace_eq_sum_trace_restrict' h hfin hmaps, Finset.sum_congr rfl fun i _ ↦ hterm i]
  refine Finset.sum_congr_of_eq_on_inter (fun i _ hi ↦ ?_) (fun i _ hi ↦ ?_) fun _ _ _ ↦ rfl
  · by_contra hne
    exact hi (hs i (hfin.mem_toFinset.mp ‹_›) (right_ne_zero_of_mul hne))
  · have : W i = ⊥ := not_not.mp fun hne ↦ hi (hfin.mem_toFinset.mpr hne)
    rw [this, _root_.finrank_bot, Nat.cast_zero, zero_mul]

/-- **Trace on complementary invariant submodules.** If `A` and `B` are complementary finite free
submodules preserved by `f`, then the trace of `f` is the sum of the traces of its restrictions to
`A` and `B`. -/
theorem trace_eq_trace_restrict_add_trace_restrict
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} [Module.Free R A] [Module.Finite R A]
    [Module.Free R B] [Module.Finite R B] (hAB : IsCompl A B) (f : M →ₗ[R] M)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    trace R M f = trace R A (f.restrict hA) + trace R B (f.restrict hB) := by
  rw [← trace_prodMap', ← Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict hAB hA hB,
    trace_conj']

/-- **Trace of an endomorphism with values in a line.** Over an integral domain `R`, if an
endomorphism `f` of a finite free module takes values in the line `R ∙ v` through an eigenvector
`v ≠ 0` with eigenvalue `c`, then its trace is `c`. -/
theorem trace_eq_of_range_le_span_singleton
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {f : M →ₗ[R] M} {v : M} {c : R} (hv : v ≠ 0) (hf : f v = c • v)
    (hrange : range f ≤ Submodule.span R {v}) : trace R M f = c := by
  -- Write `f` as `x ↦ φ x • v` for a linear functional `φ`; then the trace is `φ v = c`.
  let φ : M →ₗ[R] R := (LinearEquiv.toSpanNonzeroSingleton R M v hv).symm.toLinearMap ∘ₗ
    f.codRestrict _ fun x ↦ hrange (mem_range_self f x)
  have hφ (x : M) : φ x • v = f x := by
    rw [comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul, codRestrict_apply]
  have h : f = φ.smulRight v := ext fun x ↦ by rw [smulRight_apply, hφ]
  rw [h, trace_smulRight]
  exact smul_left_injective R hv ((hφ v).trans hf)

/-- **Trace on a spanned invariant line.** Over an integral domain `R`, if `v ≠ 0` in a torsion-free
`R`-module `M` is an eigenvector of `f` with eigenvalue `c`, then the restriction of `f` to `R ∙ v`
has trace `c`. -/
theorem trace_restrict_span_singleton
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {v : M} (hv : v ≠ 0) {f : M →ₗ[R] M} {c : R}
    (hf : f v = c • v)
    (hspan : ∀ x ∈ Submodule.span R ({v} : Set M), f x ∈ Submodule.span R ({v} : Set M) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hf]
      exact (Submodule.span R {v}).smul_mem a
        ((Submodule.span R {v}).smul_mem c (Submodule.mem_span_singleton_self v))) :
    trace R (Submodule.span R ({v} : Set M)) (f.restrict hspan) = c := by
  have : Module.Free R (Submodule.span R ({v} : Set M)) :=
    .of_equiv (LinearEquiv.toSpanNonzeroSingleton R M v hv)
  refine trace_eq_of_range_le_span_singleton (v := ⟨v, Submodule.mem_span_singleton_self v⟩)
    (fun h ↦ hv (congrArg Subtype.val h)) (Subtype.ext (by simpa using hf)) fun x _ ↦ ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  exact Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext (by simpa using ha)⟩

/-- **An endomorphism without diagonal blocks has trace zero.** Let `M` be the internal direct sum
of submodules `N i`, and let `f` map each `N i` into `N (σ i)` with `σ i ≠ i`. Then the trace of `f`
is zero. Unlike Mathlib's `LinearMap.trace_eq_zero_of_mapsTo_ne`, this needs no Noetherian
hypothesis, and the summands need not be free. -/
theorem trace_eq_zero_of_isInternal_of_mapsTo_ne {R M ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [DecidableEq ι] {N : ι → Submodule R M}
    (h : DirectSum.IsInternal N) {σ : ι → ι} (hσ : ∀ i, σ i ≠ i) {f : M →ₗ[R] M}
    (hf : ∀ i, Set.MapsTo f (N i) (N (σ i))) : trace R M f = 0 := by
  classical
  by_cases hM : Module.Finite R M
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM, LinearMap.zero_apply]
  let _ := h.chooseDecomposition
  let p (i : ι) : M →ₗ[R] M :=
    (N i).subtype ∘ₗ DirectSum.component R ι _ i ∘ₗ (DirectSum.decomposeLinearEquiv N).toLinearMap
  have hp (i : ι) (x : M) : p i x = DirectSum.decompose N x i := by
    simp [p, ← DirectSum.apply_eq_component, DirectSum.decomposeLinearEquiv_apply]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  -- As `M` is finite, finitely many of the projections `p i` add up to the identity.
  let T := s.biUnion fun x ↦ (DirectSum.decompose N x).support
  have hT : ∑ i ∈ T, p i = LinearMap.id := ext_on hs fun x hx ↦ by
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      ← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hx)]
    · exact DirectSum.sum_support_decompose N x
    · exact fun i _ hi ↦ by rw [hp, DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
  have hpf (i : ι) : p i * (f * p i) = 0 := ext fun x ↦ by
    simpa [hp] using
      DirectSum.decompose_of_mem_ne N (hf i (DirectSum.decompose N x i).property) (hσ i)
  have hpp (i : ι) : p i * p i = p i := ext fun x ↦ by simp [hp]
  calc trace R M f = ∑ i ∈ T, trace R M (f * p i) := by
        rw [← map_sum, ← Finset.mul_sum, hT, ← Module.End.one_eq_id, mul_one]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [← hpp, ← mul_assoc, trace_mul_comm, hpf, map_zero]

end LinearMap
