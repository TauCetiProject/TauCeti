/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Span.Complement
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Linear independence on images and on subsets of a finite index type

A family `v` is linearly independent on the image `f '' s` of a set under a map injective on `s`
exactly when `v ∘ f` is linearly independent on `s`. This is the linear counterpart of Mathlib's
`affineIndepOn_image_iff`, combining `LinearIndepOn.comp_of_image` and
`LinearIndepOn.image_of_comp`.

When the index type is finite, linear independence of the subfamily indexed by a set `s` can be
tested on coefficient functions on the whole index type that vanish off `s`, with sums over all
indices. This is the subfamily counterpart of Mathlib's `Fintype.linearIndependent_iff`, and the
form in which Carathéodory-type reductions of finite linear combinations use it.

Over a division ring of characteristic zero, rescaling the vectors of a linearly independent
subfamily by nonzero natural numbers keeps it linearly independent.

The spans of two subfamilies of a linearly independent family meet in the span of the common
subfamily, the analogue of `Finsupp.supported_inter`. For a basis these spans are its coordinate
subspaces. One of the two spans can be taken over a semiring `A` that acts on the module through the
semiring `R` of scalars, and then the intersection is a span over `A`. For the spans over `R`,
independence of the family is only needed on the union of the two index sets. In that situation a
combination of the vectors indexed by the first set lies in the span of those indexed by the second
exactly when its coefficients vanish off the second set.

The spans of two complementary subfamilies of a linearly independent family `v` are complementary in
the span of `v`. This also holds for the spans over `A`, and `A → R` need not be injective.

In a vanishing combination `∑ᵢ fᵢ • v (cls i)` of a linearly independent family, indexed by an
arbitrary finite set through a map `cls`, the coefficients over each fibre of `cls` sum to zero.

A homomorphism from the `ℤ`-span of a `ℤ`-linearly independent family in `M` to a commutative group
can take any values on the family. It need not extend to a homomorphism on `M`, but it extends to a
function on `M` that is equivariant for translation by the members of the family.

A linearly independent `k`-tuple spans a subspace of dimension `k`.

## Main results

* `TauCeti.linearIndepOn_image_iff`: linear independence on `f '' s` versus of `v ∘ f` on `s`.
* `Fintype.linearIndepOn_iff`: linear independence of a subfamily of a finite family, in terms of
  coefficient functions vanishing off the subfamily.
* `LinearIndepOn.nsmul`: rescaling by nonzero natural numbers keeps linear independence.
* `LinearIndependent.span_image_inf_span_image`: the `A`-span of one subfamily and the `R`-span of
  another meet in the `A`-span of the common subfamily.
* `LinearIndependent.span_range_inf_span_image`: the `A`-span of a subfamily is the intersection of
  the `A`-span of the family with the `R`-span of the subfamily.
* `LinearIndependent.span_image_inter`: the spans of two subfamilies of a linearly independent
  family meet in the span of the common subfamily.
* `LinearIndepOn.span_image_inter`: the same when the family is linearly independent only on the
  union of the two index sets.
* `LinearIndepOn.sum_smul_mem_span_image_iff`: for a family linearly independent on `s ∪ t`, a
  combination with coefficients vanishing off `s` lies in the span of the subfamily indexed by `t`
  exactly when its coefficients also vanish off `t`.
* `LinearIndependent.disjoint_span_image_of_isScalarTower`: the `A`-spans of two disjoint
  subfamilies of a family that is linearly independent over `R` meet in `0`.
* `LinearIndependent.isCompl_submoduleOf_span_image`: the `A`-spans of two complementary subfamilies
  are complementary in the `A`-span of the family.
* `LinearIndependent.sum_filter_eq_zero_of_sum_smul_comp_eq_zero`: in a vanishing combination
  `∑ᵢ fᵢ • v (cls i)`, the coefficients over each fibre of `cls` sum to zero.
* `LinearIndependent.exists_forall_add_eq_mul`: functions on `M` that are multiplied by prescribed
  elements of a commutative group under translation by the members of the family.
* `LinearIndependent.finrank_span_range_fin`: the span of a linearly independent `k`-tuple has
  dimension `k`.
-/

public section

namespace TauCeti

variable {ι ι' R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A family `v` is linearly independent on `f '' s` exactly when `v ∘ f` is linearly independent
on `s`, for `f` injective on `s`. -/
theorem linearIndepOn_image_iff {s : Set ι} {f : ι → ι'} (v : ι' → M) (hf : Set.InjOn f s) :
    LinearIndepOn R v (f '' s) ↔ LinearIndepOn R (v ∘ f) s :=
  ⟨fun h ↦ h.comp_of_image hf, fun h ↦ h.image_of_comp f v⟩

end TauCeti

/-- Rescaling the vectors of a linearly independent subfamily by nonzero natural numbers keeps it
linearly independent, over a division ring of characteristic zero. -/
theorem LinearIndepOn.nsmul {K M ι : Type*} [DivisionRing K] [CharZero K] [AddCommGroup M]
    [Module K M] {v : ι → M} {s : Set ι} (hv : LinearIndepOn K v s) {m : ι → ℕ}
    (hm : ∀ j ∈ s, m j ≠ 0) : LinearIndepOn K (fun j ↦ m j • v j) s := by
  have heq : (fun j : s ↦ m j • v j) =
      (fun j : s ↦ Units.mk0 (m j : K) (Nat.cast_ne_zero.2 (hm j j.property))) •
        fun j : s ↦ v j := by
    funext j
    simp [Units.smul_def, Nat.cast_smul_eq_nsmul]
  rw [LinearIndepOn, heq]
  exact hv.linearIndependent.units_smul _

/-- **Linear independence of a subfamily of a finite family.** The vectors `v i` with `i ∈ s` are
linearly independent exactly when every coefficient function vanishing off `s` with
`∑ i, a i • v i = 0` is zero. -/
theorem Fintype.linearIndepOn_iff {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype ι] {v : ι → M} {s : Set ι} :
    LinearIndepOn R v s ↔ ∀ a : ι → R, (∀ i ∉ s, a i = 0) → ∑ i, a i • v i = 0 → ∀ i, a i = 0 := by
  rw [_root_.linearIndepOn_iff]
  constructor
  · intro h a has hsum i
    have hmem : (Finsupp.linearEquivFunOnFinite R R ι).symm a ∈ Finsupp.supported R R s := by
      rw [Finsupp.mem_supported']
      exact has
    have h0 := h _ hmem (by
      rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
        Fintype.linearCombination_apply, hsum])
    simpa using DFunLike.congr_fun h0 i
  · intro h l hl hsum
    ext i
    refine h l (fun j hj ↦ (Finsupp.mem_supported' R l).1 hl j hj) ?_ i
    rw [← Fintype.linearCombination_apply, ← hsum,
      ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]
    congr 1
    ext j
    simp

section InterImage

open Submodule

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {v : ι → M}

/-- Let `v` be a family that is linearly independent over `R`, and let `A` act on the module through
`R`. The `A`-span of the `v i` with `i ∈ s` and the `R`-span of the `v i` with `i ∈ t` meet in the
`A`-span of the `v i` with `i ∈ s ∩ t`. -/
theorem LinearIndependent.span_image_inf_span_image {A : Type*} [Semiring A] [SMul A R]
    [Module A M] [IsScalarTower A R M] (hv : LinearIndependent R v) (s t : Set ι) :
    span A (v '' s) ⊓ (span R (v '' t)).restrictScalars A = span A (v '' (s ∩ t)) := by
  refine le_antisymm (fun x ⟨hs, ht⟩ ↦ ?_)
    (le_inf (span_mono (Set.image_mono Set.inter_subset_left))
      ((span_mono (Set.image_mono Set.inter_subset_right)).trans (span_le_restrictScalars A R _)))
  rw [← Set.inter_union_sdiff s t, Set.image_union, span_union] at hs
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hs
  -- By linear independence, the coefficients of the part `z` outside `t` are `0`.
  obtain ⟨l, hl, hly⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1
    (span_le_restrictScalars A R _ hy)
  obtain ⟨m, hm, hmz⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1
    (span_le_restrictScalars A R _ hz)
  obtain ⟨n, hn, hnx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 ht
  have h : n = l + m := hv (by rw [hnx, map_add, hly, hmz])
  have hm0 : m = 0 := Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ t
    · exact (Finsupp.mem_supported' R m).1 hm i fun hi' ↦ hi'.2 hi
    · simpa [(Finsupp.mem_supported' R n).1 hn i hi,
        (Finsupp.mem_supported' R l).1 hl i fun hi' ↦ hi hi'.2] using (DFunLike.congr_fun h i).symm
  rwa [← hmz, hm0, map_zero, add_zero]

/-- The `A`-span of part of a family `v` that is linearly independent over `R` is the intersection
of the `A`-span of `v` with the `R`-span of that part. -/
theorem LinearIndependent.span_range_inf_span_image {A : Type*} [Semiring A] [SMul A R]
    [Module A M] [IsScalarTower A R M] (hv : LinearIndependent R v) (s : Set ι) :
    span A (Set.range v) ⊓ (span R (v '' s)).restrictScalars A = span A (v '' s) := by
  rw [← Set.image_univ, hv.span_image_inf_span_image, Set.univ_inter]

/-- **Spans of subfamilies meet in the span of the common subfamily**: for a linearly independent
family `v`, the span of the `v i` with `i ∈ s ∩ t` is the intersection of the spans of the `v i`
with `i ∈ s` and of those with `i ∈ t`. For a basis these spans are coordinate subspaces, and this
is the analogue of `Finsupp.supported_inter`. -/
theorem LinearIndependent.span_image_inter (hv : LinearIndependent R v) (s t : Set ι) :
    span R (v '' (s ∩ t)) = span R (v '' s) ⊓ span R (v '' t) := by
  rw [← hv.span_image_inf_span_image, restrictScalars_self]

/-- **Spans of parts of a subfamily meet in the span of the common part**: if `v` is linearly
independent on `s ∪ t`, the span of the `v i` with `i ∈ s ∩ t` is the intersection of the spans of
the `v i` with `i ∈ s` and of those with `i ∈ t`. -/
theorem LinearIndepOn.span_image_inter {s t : Set ι} (hv : LinearIndepOn R v (s ∪ t)) :
    span R (v '' (s ∩ t)) = span R (v '' s) ⊓ span R (v '' t) := by
  -- Restrict to the subtype `s ∪ t`, where `v` is linearly independent.
  have himage : ∀ u ⊆ s ∪ t, (fun x : ↥(s ∪ t) ↦ v x) '' (Subtype.val ⁻¹' u) = v '' u := by
    intro u hu
    rw [show (fun x : ↥(s ∪ t) ↦ v x) = v ∘ Subtype.val from rfl, Set.image_comp,
      Subtype.image_preimage_coe, Set.inter_eq_right.2 hu]
  have h := LinearIndependent.span_image_inter hv (Subtype.val ⁻¹' s) (Subtype.val ⁻¹' t)
  rwa [← Set.preimage_inter, himage _ (Set.inter_subset_left.trans Set.subset_union_left),
    himage _ Set.subset_union_left, himage _ Set.subset_union_right] at h

end InterImage

/-- **Membership of a combination in the span of a part.** Let `v` be a finite family that is
linearly independent on `s ∪ t`, and let `c` be a coefficient function vanishing off `s`. Then
`∑ i, c i • v i` lies in the span of the `v i` with `i ∈ t` exactly when `c` also vanishes off
`t`. -/
theorem LinearIndepOn.sum_smul_mem_span_image_iff {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] {v : ι → M} {s t : Set ι} (hv : LinearIndepOn R v (s ∪ t))
    {c : ι → R} (hc : ∀ i ∉ s, c i = 0) :
    ∑ i, c i • v i ∈ Submodule.span R (v '' t) ↔ ∀ i ∉ t, c i = 0 := by
  constructor
  · intro h
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 h
    -- The coefficient functions `c` and `l` of the same vector are supported on `s ∪ t`, hence
    -- agree.
    have hcl := linearIndepOn_iffₛ.1 hv (Finsupp.equivFunOnFinite.symm c)
      ((Finsupp.mem_supported' R _).2 fun i hi ↦ by
        simpa using hc i fun h ↦ hi (Or.inl h))
      l (Finsupp.supported_mono Set.subset_union_right hl)
      (by rw [hlx, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ fun i ↦ zero_smul R (v i)]; simp)
    intro i hi
    rw [show c i = l i by simpa using DFunLike.congr_fun hcl i]
    exact (Finsupp.mem_supported' R l).1 hl i hi
  · intro h
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ t
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v hi))
    · simp [h i hi]

section ComplementaryImage

open Submodule

namespace LinearIndependent

variable {A R M ι : Type*} [Semiring A] [Semiring R] [SMul A R] [AddCommMonoid M] [Module A M]
  [Module R M] [IsScalarTower A R M] {v : ι → M}

variable (A) in
/-- For a family that is linearly independent over `R`, the `A`-spans of two disjoint parts meet in
`0`. -/
theorem disjoint_span_image_of_isScalarTower (hv : LinearIndependent R v) {s t : Set ι}
    (hst : Disjoint s t) : Disjoint (span A (v '' s)) (span A (v '' t)) :=
  disjoint_def.2 fun x hx hx' ↦ disjoint_def.1 (hv.disjoint_span_image hst) x
    (span_le_restrictScalars A R _ hx) (span_le_restrictScalars A R _ hx')

variable (A) in
/-- **The span of part of a linearly independent family is a direct summand.** For complementary
sets `s` and `t` of indices, the `A`-spans of the `v i` with `i ∈ s` and with `i ∈ t` are
complementary submodules of the `A`-span of `v`. -/
theorem isCompl_submoduleOf_span_image (hv : LinearIndependent R v) {s t : Set ι}
    (hst : IsCompl s t) :
    IsCompl ((span A (v '' s)).submoduleOf (span A (Set.range v)))
      ((span A (v '' t)).submoduleOf (span A (Set.range v))) := by
  refine isCompl_comap_subtype_iff.2 ⟨(hv.disjoint_span_image_of_isScalarTower A hst.disjoint).mono
    inf_le_right inf_le_right, ?_⟩
  rw [inf_eq_right.2 (span_mono (Set.image_subset_range v s)),
    inf_eq_right.2 (span_mono (Set.image_subset_range v t)), ← hst.compl_eq,
    span_image_sup_span_image_compl]

end LinearIndependent

end ComplementaryImage

/-- **Fibrewise vanishing of coefficients.** If `v` is linearly independent and a combination
`∑ i ∈ t, f i • v (cls i)`, indexed by an arbitrary finite set through a map `cls`, vanishes, then
the coefficients over each fibre of `cls` sum to zero: `∑_{cls i = r} f i = 0` for every `r`. -/
theorem LinearIndependent.sum_filter_eq_zero_of_sum_smul_comp_eq_zero {σ κ R M : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq σ] {v : σ → M}
    (hv : LinearIndependent R v) {t : Finset κ} {f : κ → R} {cls : κ → σ}
    (hsum : ∑ i ∈ t, f i • v (cls i) = 0) (r : σ) :
    ∑ i ∈ t with cls i = r, f i = 0 := by
  have h : ∑ i ∈ t, Finsupp.single (cls i) (f i) = 0 :=
    hv (by simpa [map_sum, Finsupp.linearCombination_single] using hsum)
  simpa [Finsupp.single_apply, Finset.sum_filter, eq_comm] using DFunLike.congr_fun h r

/-- For a `ℤ`-linearly independent family `v` in `M` and elements `ψ i` of a commutative group,
there is a function `s` on `M`, not a homomorphism in general, with `s (x + v i) = s x * ψ i` for
all `x` and `i`. The family need not span `M`: choose `s` on each coset of its `ℤ`-span. -/
theorem LinearIndependent.exists_forall_add_eq_mul {ι M G : Type*} [AddCommGroup M] [CommGroup G]
    {v : ι → M} (hv : LinearIndependent ℤ v) (ψ : ι → G) :
    ∃ s : M → G, ∀ x i, s (x + v i) = s x * ψ i := by
  let Λ := Submodule.span ℤ (Set.range v)
  let χ : Λ →ₗ[ℤ] Additive G := (Module.Basis.span hv).constr ℤ fun i ↦ .ofMul (ψ i)
  have hmem (x : M) : x - (Submodule.Quotient.mk (p := Λ) x).out ∈ Λ :=
    (Submodule.Quotient.eq Λ).1 (Quotient.out_eq _).symm
  refine ⟨fun x ↦ (χ ⟨_, hmem x⟩).toMul, fun x i ↦ ?_⟩
  have hi : v i ∈ Λ := Submodule.subset_span ⟨i, rfl⟩
  have hχ : χ ⟨v i, hi⟩ = .ofMul (ψ i) := by
    rw [← (Module.Basis.span hv).constr_basis ℤ (fun i ↦ Additive.ofMul (ψ i)) i]
    exact congrArg χ (Module.Basis.span_apply hv i).symm
  have hout : Submodule.Quotient.mk (p := Λ) (x + v i) = Submodule.Quotient.mk x :=
    (Submodule.Quotient.eq Λ).2 (by simpa using hi)
  have h : (⟨_, hmem (x + v i)⟩ : Λ) = ⟨_, hmem x⟩ + ⟨v i, hi⟩ :=
    Subtype.ext (by simp only [hout, Submodule.coe_add, add_sub_right_comm])
  dsimp only
  rw [h, map_add, hχ, toMul_add, toMul_ofMul]

/-- The span of a linearly independent `k`-tuple has dimension `k`. -/
theorem LinearIndependent.finrank_span_range_fin {R M : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] {k : ℕ} {u : Fin k → M}
    (hu : LinearIndependent R u) : Module.finrank R (Submodule.span R (Set.range u)) = k :=
  (finrank_span_eq_card hu).trans (Fintype.card_fin k)
