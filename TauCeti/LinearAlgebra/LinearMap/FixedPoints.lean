/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Basis.Span.Extend

/-!
# The span of the fixed vectors of a semilinear map

For a `σ`-semilinear endomorphism `F` of a module, the fixed vectors `fixedPoints F` form only an
additive subgroup, not a submodule, when `σ` is not the identity. Their span is still mapped into
itself by `F`, so `F` induces a semilinear map on the quotient by this span. When `F` is injective
and `σ` is surjective, `F` maps the span onto itself, and the induced map on the quotient is
injective. This is how fixed vectors of Frobenius-semilinear maps are shown to span: a fixed vector
of the quotient lifts to an almost fixed vector.

Over a field, periodic vectors are spanned by fixed vectors as soon as `σ` has an orbit of the same
length. If `c` has minimal period `n` under `σ` and `F ^ n x = x`, then the orbit sums
`∑ i < n, F ^ i (c ^ j • x) = ∑ i < n, σ ^ i (c) ^ j • F ^ i x` are fixed, and since the `σ ^ i (c)`
are distinct, inverting a Vandermonde matrix expresses `x` through them. This is Galois descent for
the cyclic group of order `n`, in a form that does not mention the fixed field of `σ ^ n`.

A linear map `f` intertwining two linear endomorphisms, `f ∘ₗ T = T' ∘ₗ f`, intertwines `T - 1`
and `T' - 1`, so it maps the fixed vectors `ker (T - 1)` of `T` and the range of `T - 1` into
those of `T'`. If `Q * (T - 1) = S - 1`, then a linear map that intertwines `T` and `Q` with `T'`
and `Q'` also intertwines `S` with the corresponding `S'`.

## Main results

* `Module.Basis.isFixedPt_iff_forall_repr`: in a basis of fixed vectors, a vector is fixed if and
  only if its coordinates are fixed by `σ`.
* `Module.Basis.coe_span_eqLocus_range`, `Module.Basis.linearIndependent_eqLocus`: such a basis
  spans the fixed vectors over the subring of the elements fixed by `σ`, and is linearly independent
  over it.
* `LinearMap.span_fixedPoints_le_comap`: the span of the fixed vectors is `F`-stable.
* `LinearMap.injective_mapQ_span_fixedPoints`: for `F` injective and `σ` surjective, the map
  induced on the quotient by that span is injective.
* `LinearMap.mem_span_fixedPoints_of_isPeriodicPt`: a vector of period `n > 0` under `F` lies in
  the span of the fixed vectors if some scalar has minimal period `n` under `σ`.
* `LinearMap.exists_basis_isFixedPt_of_iterate_apply_eq`: if `F ^ n` fixes a basis, for such an
  `n`, then there is a basis of vectors fixed by `F`.
* `LinearMap.isBaseChange_subtype_of_coe_eq_fixedPoints`: if the fixed vectors span `V` over `L`,
  then `V` is the scalar extension of the module of the fixed vectors.
* `Module.End.ker_sub_one_le_comap_of_comp_eq_comp` and
  `Module.End.range_sub_one_le_comap_of_comp_eq_comp`: a linear map intertwining `T` and `T'`
  maps the kernel and the range of `T - 1` into those of `T' - 1`.
* `Module.End.comp_eq_comp_of_mul_sub_one_eq`: for `Q * (T - 1) = S - 1` and
  `Q' * (T' - 1) = S' - 1`, a linear map intertwining `T` with `T'` and `Q` with `Q'` intertwines
  `S` with `S'`.
* `Module.End.commute_of_mul_sub_one_eq`: if `Q * (T - 1) = S - 1 = (T - 1) * Q`, then `S` commutes
  with `T`.
-/

public section

open Function Submodule

namespace Module.Basis

variable {ι R M : Type*}

/-- In a basis of vectors fixed by a `σ`-semilinear map `F`, a vector is fixed by `F` if and only if
its coordinates are fixed by `σ`. -/
theorem isFixedPt_iff_forall_repr [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}
    {F : M →ₛₗ[σ] M} (b : Basis ι R M) (hb : ∀ i, IsFixedPt F (b i)) {x : M} :
    IsFixedPt F x ↔ ∀ i, σ (b.repr x i) = b.repr x i := by
  have h i : b.repr (F x) i = σ (b.repr x i) := by
    simpa using LinearMap.repr_apply_of_forall_apply_eq_smul (a := fun _ ↦ 1) (b := b) (b' := b)
      (fun i ↦ by simpa using (hb i).eq) x i
  simp_rw [IsFixedPt, b.ext_elem_iff, h]

/-- A basis is linearly independent over the subring of the elements fixed by an endomorphism `σ` of
the ring. Together with `Module.Basis.coe_span_eqLocus_range`, a basis of vectors fixed by a
`σ`-semilinear map is a basis of the module of its fixed vectors over this subring. -/
theorem linearIndependent_eqLocus [Ring R] [AddCommGroup M] [Module R M] (σ : R →+* R)
    (b : Basis ι R M) : LinearIndependent (σ.eqLocus (.id R)) b :=
  b.linearIndependent.restrict_scalars fun x y h ↦
    Subtype.ext (by simpa [Subring.smul_def] using h)

/-- **A basis of fixed vectors spans the fixed vectors over the fixed ring.** A basis of vectors
fixed by a `σ`-semilinear map `F` spans the set of all fixed vectors of `F` over the subring of the
elements fixed by `σ`. It is linearly independent over this subring by
`Module.Basis.linearIndependent_eqLocus`. -/
theorem coe_span_eqLocus_range [Ring R] [AddCommGroup M] [Module R M] {σ : R →+* R}
    {F : M →ₛₗ[σ] M} (b : Basis ι R M) (hb : ∀ i, IsFixedPt F (b i)) :
    (span (σ.eqLocus (.id R)) (Set.range b) : Set M) = fixedPoints F := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · induction hx using span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
    | zero => exact map_zero F
    | add x y _ _ hx hy => exact (map_add F x y).trans (congrArg₂ _ hx hy)
    | smul a x _ hx => exact (map_smulₛₗ F (a : R) x).trans (congrArg₂ _ a.property hx)
  · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact sum_mem fun i _ ↦ smul_mem _ (⟨b.repr x i, (b.isFixedPt_iff_forall_repr hb).1 hx i⟩ :
      σ.eqLocus (.id R)) (subset_span ⟨i, rfl⟩)

end Module.Basis

namespace LinearMap

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- The span of the fixed vectors of a semilinear map is mapped into itself. -/
theorem span_fixedPoints_le_comap (F : M →ₛₗ[σ] M) :
    span R (fixedPoints F) ≤ (span R (fixedPoints F)).comap F :=
  mapsTo_span fun _ hx ↦ hx.apply

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- For an injective `σ`-semilinear map `F` with `σ` surjective, the map induced on the quotient by
the span of the fixed vectors is injective. -/
theorem injective_mapQ_span_fixedPoints (hσ : Surjective σ) {F : M →ₛₗ[σ] M}
    (hF : Injective F) :
    Injective ((span R (fixedPoints F)).mapQ _ F (span_fixedPoints_le_comap F)) := by
  have : RingHomSurjective σ := ⟨hσ⟩
  set U := span R (fixedPoints F)
  have hmap : U.map F = U := by
    rw [Submodule.map_span, Set.EqOn.image_eq_self (f := F) fun _ hx ↦ hx]
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U y
  rw [mapQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨u', hu', hFu⟩ := Submodule.mem_map.1 (hmap.ge hy)
  rw [Submodule.Quotient.mk_eq_zero, ← hF hFu]
  exact hu'

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K} {F : V →ₛₗ[σ] V}
  {c : K}

/-- **Cyclic descent.** Let `F` be a `σ`-semilinear endomorphism of a vector space, and let `c` be
a scalar of minimal period `n > 0` under `σ`. Then every vector `x` with `F ^ n x = x` lies in the
span of the fixed vectors of `F`. -/
theorem mem_span_fixedPoints_of_isPeriodicPt (hc : c ∈ periodicPts σ) {x : V}
    (hx : IsPeriodicPt F (minimalPeriod σ c) x) : x ∈ span K (fixedPoints F) := by
  set n := minimalPeriod σ c
  by_contra h
  -- a functional `φ` that vanishes on the fixed vectors but not at `x`
  obtain ⟨φ, hφx, hφ⟩ := exists_le_ker_of_notMem h
  -- it vanishes on the orbit sums of the vectors `c ^ j • x`
  have hsum (j : ℕ) : ∑ i : Fin n, φ (F^[i] x) * (σ^[i] c) ^ j = 0 := by
    have hper : IsPeriodicPt F.toAddMonoidHom n (c ^ j • x) := by
      have hcj : σ^[n] (c ^ j) = c ^ j := by
        rw [iterate_map_pow, (isPeriodicPt_minimalPeriod σ c).eq]
      simpa [IsPeriodicPt, IsFixedPt, TauCeti.iterate_map_smulₛₗ, hcj] using
        congrArg (c ^ j • ·) hx.eq
    have hfix : IsFixedPt F (∑ i ∈ Finset.range n, F^[i] (c ^ j • x)) := by
      simpa only [LinearMap.toAddMonoidHom_coe] using
        Finset.isFixedPt_sum_range_iterate_of_isPeriodicPt hper
    have := hφ (subset_span hfix)
    simpa [Finset.sum_range, TauCeti.iterate_map_smulₛₗ, iterate_map_pow, mul_comm] using this
  have hinj : Injective fun i : Fin n ↦ σ^[i] c := fun i j hij ↦
    Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  exact hφx (congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun j ↦ hsum j)
    ⟨0, minimalPeriod_pos_of_mem_periodicPts hc⟩)

/-- Let `F` be a `σ`-semilinear endomorphism of a vector space, and let `c` be a scalar of minimal
period `n > 0` under `σ`. If `F ^ n` fixes the vectors of a basis, then there is a basis, with the
same index type, of vectors fixed by `F` itself. -/
theorem exists_basis_isFixedPt_of_iterate_apply_eq {ι : Type*} (hc : c ∈ periodicPts σ)
    (e : Module.Basis ι K V) (he : ∀ i, F^[minimalPeriod σ c] (e i) = e i) :
    ∃ b : Module.Basis ι K V, ∀ i, IsFixedPt F (b i) := by
  refine e.exists_forall_mem_of_span_eq_top (s := fixedPoints F) (top_le_iff.1 ?_)
  rw [← e.span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  exact mem_span_fixedPoints_of_isPeriodicPt hc (he i)

/-- **Fixed vectors descend a semilinear map.** Let `F` be a `σ`-semilinear endomorphism of a vector
space `V` over `L` that is spanned by the fixed vectors of `F`, and let every element of `L` fixed
by `σ` come from `k`. If the fixed vectors form a `k`-submodule `W` of `V`, then the inclusion of
`W` is a base change from `k` to `L`: the natural map `L ⊗[k] W → V` is an isomorphism. The
dimension of `V` may be infinite. -/
theorem isBaseChange_subtype_of_coe_eq_fixedPoints {k L V : Type*} [CommSemiring k] [Field L]
    [Algebra k L] [AddCommGroup V] [Module L V] [Module k V] [IsScalarTower k L V] {σ : L →+* L}
    (hσ : fixedPoints σ ⊆ Set.range (algebraMap k L)) {F : V →ₛₗ[σ] V}
    (hF : span L (fixedPoints F) = ⊤) {W : Submodule k V} (hW : (W : Set V) = fixedPoints F) :
    IsBaseChange L W.subtype := by
  let e := Module.Basis.ofSpan hF.ge
  have he i : IsFixedPt F (e i) :=
    mem_fixedPoints.1 (Module.Basis.ofSpan_subset hF.ge (Set.mem_range_self i))
  have h : W = span k (Set.range e) := by
    refine le_antisymm (fun x hx ↦ (e.mem_span_range_iff_forall_repr_mem x).2 fun i ↦ ?_)
      (span_le.2 (Set.range_subset_iff.2 fun i ↦ hW.ge (mem_fixedPoints.2 (he i))))
    have hx' : IsFixedPt F x := mem_fixedPoints.1 (hW.le hx)
    exact hσ (mem_fixedPoints.2 ((e.isFixedPt_iff_forall_repr he).1 hx' i))
  rw [h]
  exact e.isBaseChange_span

end Field

end LinearMap

namespace Module.End

/-! ### Maps intertwining two endomorphisms -/

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {T : Module.End R M} {T' : Module.End R N} {f : M →ₗ[R] N}

/-- A linear map intertwining `T` and `T'` intertwines `T - 1` and `T' - 1`. -/
theorem sub_one_apply_of_comp_eq_comp (hf : f ∘ₗ T = T' ∘ₗ f) (x : M) :
    (T' - 1) (f x) = f ((T - 1) x) := by
  simpa using congr($hf x).symm

/-- A linear map intertwining `T` and `T'` maps `ker (T - 1)` into `ker (T' - 1)`. -/
theorem ker_sub_one_le_comap_of_comp_eq_comp (hf : f ∘ₗ T = T' ∘ₗ f) :
    LinearMap.ker (T - 1) ≤ (LinearMap.ker (T' - 1)).comap f := fun x hx ↦ by
  rw [Submodule.mem_comap, LinearMap.mem_ker, sub_one_apply_of_comp_eq_comp hf,
    LinearMap.mem_ker.1 hx, map_zero]

/-- A linear map intertwining `T` and `T'` maps `range (T - 1)` into `range (T' - 1)`. -/
theorem range_sub_one_le_comap_of_comp_eq_comp (hf : f ∘ₗ T = T' ∘ₗ f) :
    LinearMap.range (T - 1) ≤ (LinearMap.range (T' - 1)).comap f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, sub_one_apply_of_comp_eq_comp hf x⟩

/-- Let `Q * (T - 1) = S - 1` and `Q' * (T' - 1) = S' - 1`. A linear map that intertwines `T` with
`T'` and `Q` with `Q'` also intertwines `S` with `S'`. -/
theorem comp_eq_comp_of_mul_sub_one_eq {S Q : Module.End R M} {S' Q' : Module.End R N}
    (hQ : Q * (T - 1) = S - 1) (hQ' : Q' * (T' - 1) = S' - 1) (hf : f ∘ₗ T = T' ∘ₗ f)
    (hfQ : f ∘ₗ Q = Q' ∘ₗ f) : f ∘ₗ S = S' ∘ₗ f := by
  rw [sub_eq_iff_eq_add.mp hQ.symm, sub_eq_iff_eq_add.mp hQ'.symm]
  have hfQ' (y : M) : f (Q y) = Q' (f y) := by simpa using congr($hfQ y)
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
    map_add, hfQ', sub_one_apply_of_comp_eq_comp hf]

/-- If `Q * (T - 1) = S - 1 = (T - 1) * Q`, then `S` commutes with `T`. -/
theorem commute_of_mul_sub_one_eq {S Q : Module.End R M} (hQ : Q * (T - 1) = S - 1)
    (hQ' : (T - 1) * Q = S - 1) : Commute S T := by
  have h : T * Q = Q * T := by
    rw [← sub_left_inj (a := Q), ← sub_one_mul, hQ', ← hQ, mul_sub_one]
  exact (comp_eq_comp_of_mul_sub_one_eq hQ hQ rfl h).symm

end Module.End
