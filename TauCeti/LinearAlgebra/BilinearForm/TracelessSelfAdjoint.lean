/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint

/-!
# Traceless self-adjoint endomorphisms annihilating a vector

Let `B` be a bilinear form on a module `M` and let `v` be a vector of `M`. The endomorphisms of
`M` that are self-adjoint for `B`, have trace zero and annihilate `v` make up a submodule
`LinearMap.BilinForm.tracelessSelfAdjointSubmodule B v` of the endomorphisms of `M`.

When `B` is symmetric and nondegenerate on a finite-dimensional space, `A ↦ B(A ·, ·)`
identifies the self-adjoint endomorphisms with the symmetric bilinear forms. Those annihilating
a vector `v` that is not isotropic are the self-adjoint endomorphisms of the orthogonal
complement of `v`, that is, the symmetric forms on this complement, and the condition on the
trace takes the kernel of the trace on them. So this submodule is the traceless part of the
symmetric square of the orthogonal complement of `v`. The restriction of `B` corresponds to the
identity of the complement, of trace `n - 1` for a space of dimension `n`. When `n ≠ 1` in the
base field, the condition on the trace therefore removes the nonzero multiples of the
restriction of `B`, and the symmetric square of the complement is the direct sum of this
submodule and of the line spanned by the restriction of `B`. When `n = 1` in the base field,
the multiples of the restriction of `B` have trace zero and stay in this submodule.

An equivalence `e` preserving `B` acts on the endomorphisms by conjugation. Conjugation
preserves self-adjointness and the trace, and it carries the endomorphisms annihilating `v` to
those annihilating `e v`.

## The decomposition of the self-adjoint endomorphisms

Let `B` be a symmetric bilinear form on a vector space `V` of finite dimension `n` over a field
`K`, and let `v` be a vector with `B(v, v) ≠ 0`. Suppose that `n ≠ 1` in `K`. Then every
endomorphism `A` self-adjoint for `B` is in exactly one way a sum

```text
A = a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T
```

with `a` and `b` in `K`, with `w` orthogonal to `v`, and with `T` a traceless self-adjoint
endomorphism annihilating `v`. Indeed `A v = (a + b B(v, v)) v + B(v, v) w` determines `w` and
`a + b B(v, v)`, and the trace of `A` is `n a + b B(v, v)`. Conjugation with an equivalence `e`
preserving `B` and fixing `v` acts on each term separately: the scalars `a` and `b` do not
change, `w` becomes `e w`, and `T` becomes its conjugate. So the self-adjoint endomorphisms
decompose, compatibly with the equivalences preserving `B` and fixing `v`, into two copies of
`K`, the orthogonal complement of `v` and the traceless self-adjoint endomorphisms annihilating
`v`.

The hypothesis on `n` cannot be dropped: when `n = 1` in `K`, the projection
`1 - B(v, v)⁻¹ B(v, ·) v` onto the orthogonal complement of `v` has trace zero, so it is a
traceless self-adjoint endomorphism annihilating `v` and also a combination of `1` and
`B(v, ·) v`.

When `B` is moreover nondegenerate, the self-adjoint endomorphisms have dimension
`n (n + 1) / 2`. Under the same hypotheses `B(v, v) ≠ 0` and `n ≠ 1` in `K`, the decomposition
then gives the dimension `n (n + 1) / 2 - (n + 1)` of the traceless self-adjoint endomorphisms
annihilating `v`.

## Main declarations

* `LinearMap.BilinForm.tracelessSelfAdjointSubmodule`: the traceless self-adjoint endomorphisms
  annihilating a vector.
* `LinearMap.IsOrthogonal.isSelfAdjoint_conj_iff`: conjugation by an equivalence preserving the
  form preserves self-adjointness.
* `LinearMap.IsOrthogonal.conj_mem_tracelessSelfAdjointSubmodule_iff`: conjugation by an
  equivalence `e` preserving the form carries the submodule at `v` to the submodule at `e v`.
* `LinearMap.BilinForm.prodEquivSelfAdjointSubmodule`: the decomposition of the self-adjoint
  endomorphisms at a vector `v` with `B(v, v) ≠ 0`, for a symmetric form on a space of
  dimension `n` with `n ≠ 1` in `K`.
* `LinearMap.IsOrthogonal.conj_coe_prodEquivSelfAdjointSubmodule_apply`: conjugation by an
  equivalence preserving the form and fixing `v` acts on the terms of the decomposition.
* `LinearMap.BilinForm.finrank_tracelessSelfAdjointSubmodule`: for a nondegenerate symmetric
  form on a space of dimension `n` with `n ≠ 1` in `K` and a vector `v` with `B(v, v) ≠ 0`, the
  dimension `n (n + 1) / 2 - (n + 1)` of the traceless self-adjoint endomorphisms annihilating
  `v`.
-/

public section

open Module

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {A : Module.End R M} {v : M}

namespace BilinForm

variable (B v) in
/-- The endomorphisms that are self-adjoint for the bilinear form `B`, have trace zero and
annihilate the vector `v`. If `M` has no finite basis, the trace is `0` by convention and the
condition on it is empty. -/
noncomputable def tracelessSelfAdjointSubmodule : Submodule R (Module.End R M) :=
  B.selfAdjointSubmodule ⊓ LinearMap.ker (LinearMap.trace R M) ⊓
    LinearMap.ker (LinearMap.applyₗ v)

/-- An endomorphism lies in `LinearMap.BilinForm.tracelessSelfAdjointSubmodule B v` exactly when
it is self-adjoint for `B`, has trace zero and annihilates `v`. -/
@[simp]
theorem mem_tracelessSelfAdjointSubmodule_iff :
    A ∈ B.tracelessSelfAdjointSubmodule v ↔
      B.IsSelfAdjoint A ∧ LinearMap.trace R M A = 0 ∧ A v = 0 := by
  simp [tracelessSelfAdjointSubmodule, and_assoc]

end BilinForm

namespace IsOrthogonal

variable {e : M ≃ₗ[R] M}

/-- The conjugate `e A e⁻¹` of an endomorphism `A` by an equivalence `e` preserving the bilinear
form `B` is self-adjoint for `B` exactly when `A` is. -/
theorem isSelfAdjoint_conj_iff (he : B.IsOrthogonal e) :
    B.IsSelfAdjoint (e.conj A) ↔ B.IsSelfAdjoint A := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h (e x) (e y)
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, he _ _] using hxy
  · have hxy := h (e.symm x) (e.symm y)
    rw [← he, ← he (e.symm x)] at hxy
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using hxy

/-- Conjugation by an equivalence `e` preserving the bilinear form `B` carries the traceless
self-adjoint endomorphisms annihilating `v` to those annihilating `e v`. -/
theorem conj_mem_tracelessSelfAdjointSubmodule_iff (he : B.IsOrthogonal e) :
    e.conj A ∈ B.tracelessSelfAdjointSubmodule (e v) ↔
      A ∈ B.tracelessSelfAdjointSubmodule v := by
  simp [he.isSelfAdjoint_conj_iff]

end IsOrthogonal

end CommRing

/-! ### The decomposition of the self-adjoint endomorphisms -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {v : V}

namespace BilinForm

/-- The sum `a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T`, as a linear map in
`(a, b, w, T)`. -/
private noncomputable def decompositionSum (B : LinearMap.BilinForm K V) (v : V) :
    K × K × V × Module.End K V →ₗ[K] Module.End K V :=
  (LinearMap.toSpanSingleton K _ 1).coprod
    ((LinearMap.toSpanSingleton K _ ((B v).smulRight v)).coprod
      ((LinearMap.smulRightₗ (B v) + LinearMap.smulRightₗ.flip v ∘ₗ B).coprod LinearMap.id))

/-- The value of the sum. -/
private theorem decompositionSum_apply (a b : K) (w : V) (T : Module.End K V) :
    decompositionSum B v (a, b, w, T) = a • (1 : Module.End K V) + b • (B v).smulRight v +
      ((B v).smulRight w + (B w).smulRight v) + T := by
  simp [decompositionSum, add_assoc, Algebra.algebraMap_eq_smul_one]

/-- The sum is self-adjoint for a symmetric form when its last term is. -/
private theorem isSelfAdjoint_decompositionSum (hB : B.IsSymm) (a b : K) (w : V)
    {T : Module.End K V} (hT : B.IsSelfAdjoint T) :
    B.IsSelfAdjoint (decompositionSum B v (a, b, w, T)) := by
  rw [decompositionSum_apply]
  exact (((isAdjointPair_id.smul a).add ((hB.isAdjointPair_smulRight v v).smul b)).add
    (hB.isSelfAdjoint_smulRight_add_smulRight v w)).add hT

/-- The value of the sum at `v`, for `w` orthogonal to `v` and `T` annihilating `v`. -/
private theorem decompositionSum_apply_self (hB : B.IsSymm) (a b : K) {w : V} (hw : B v w = 0)
    {T : Module.End K V} (hT : T v = 0) :
    decompositionSum B v (a, b, w, T) v = (a + b * B v v) • v + B v v • w := by
  simp [decompositionSum_apply, (hB.eq w v).trans hw, hT, add_smul, mul_smul]

/-- The sum, for `w` in the orthogonal complement of `v` and `T` a traceless self-adjoint
endomorphism annihilating `v`, as a linear map into the self-adjoint endomorphisms. -/
private noncomputable def decompositionMap (hB : B.IsSymm) (v : V) :
    (K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) →ₗ[K]
      B.selfAdjointSubmodule :=
  (decompositionSum B v ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap
    ((B.orthogonal (K ∙ v)).subtype.prodMap
      (B.tracelessSelfAdjointSubmodule v).subtype))).codRestrict B.selfAdjointSubmodule fun p ↦
    isSelfAdjoint_decompositionSum hB _ _ _
      (mem_tracelessSelfAdjointSubmodule_iff.mp p.2.2.2.property).1

/-- The value of the sum, as an endomorphism. -/
private theorem coe_decompositionMap_apply (hB : B.IsSymm)
    (p : K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) :
    (decompositionMap hB v p : Module.End K V) =
      decompositionSum B v (p.1, p.2.1, p.2.2.1, p.2.2.2) :=
  rfl

variable [FiniteDimensional K V]

/-- The trace of the sum, for `w` orthogonal to `v` and `T` of trace zero. -/
private theorem trace_decompositionSum (hB : B.IsSymm) (a b : K) {w : V} (hw : B v w = 0)
    {T : Module.End K V} (hT : LinearMap.trace K V T = 0) :
    LinearMap.trace K V (decompositionSum B v (a, b, w, T)) =
      a * finrank K V + b * B v v := by
  simp [decompositionSum_apply, (hB.eq w v).trans hw, hT, hw, trace_smulRight, trace_one]

/-- The terms of the sum are determined by the sum: a sum that vanishes has vanishing terms. -/
private theorem eq_zero_of_decompositionSum_eq_zero (hB : B.IsSymm) (hv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1) {a b : K} {w : V} (hw : B v w = 0) {T : Module.End K V}
    (hT : T ∈ B.tracelessSelfAdjointSubmodule v) (h : decompositionSum B v (a, b, w, T) = 0) :
    a = 0 ∧ b = 0 ∧ w = 0 ∧ T = 0 := by
  obtain ⟨-, hT1, hT2⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp hT
  -- Pairing the value at `v` with `v` gives `a + b B(v, v) = 0`, and then `w = 0`.
  have h1 := decompositionSum_apply_self hB a b hw hT2
  rw [h, LinearMap.zero_apply] at h1
  have h2 : a + b * B v v = 0 := by
    have h' := congrArg (B v) h1
    simpa [hw, hv] using h'.symm
  have hw0 : w = 0 := by simpa [h2, hv] using h1.symm
  -- The trace gives `(n - 1) a = 0`.
  have h3 := trace_decompositionSum hB a b hw hT1
  rw [h, map_zero] at h3
  have ha : a = 0 := by
    have h' : a * ((finrank K V : K) - 1) = 0 := by linear_combination -h2 - h3
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hn)
  have hb : b = 0 := by simpa [ha, hv] using h2
  refine ⟨ha, hb, hw0, ?_⟩
  simpa [decompositionSum_apply, ha, hb, hw0] using h

/-- Every endomorphism self-adjoint for a symmetric form is such a sum, with `w` orthogonal to
`v` and `T` a traceless self-adjoint endomorphism annihilating `v`. -/
private theorem exists_decompositionSum_eq (hB : B.IsSymm) (hv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1) {A : Module.End K V} (hA : B.IsSelfAdjoint A) :
    ∃ (a b : K) (w : V) (T : Module.End K V), B v w = 0 ∧
      T ∈ B.tracelessSelfAdjointSubmodule v ∧ decompositionSum B v (a, b, w, T) = A := by
  -- The coefficients: `α` is the component of `A v` along `v`, and `a + b B(v, v) = α`.
  obtain ⟨α, hα⟩ : ∃ α : K, α * B v v = B v (A v) := ⟨_, div_mul_cancel₀ _ hv⟩
  obtain ⟨a, ha⟩ : ∃ a : K, a * ((finrank K V : K) - 1) = LinearMap.trace K V A - α :=
    ⟨_, div_mul_cancel₀ _ (sub_ne_zero.mpr hn)⟩
  obtain ⟨b, hb⟩ : ∃ b : K, a + b * B v v = α := ⟨(α - a) / B v v, by field_simp; ring⟩
  obtain ⟨w, hw, hwv⟩ : ∃ w : V, B v v • w = A v - α • v ∧ B v w = 0 :=
    ⟨(B v v)⁻¹ • (A v - α • v), by simp [smul_smul, hv], by simp [← hα]⟩
  -- The remainder `T` is self-adjoint, of trace zero, and annihilates `v`.
  refine ⟨a, b, w, A - decompositionSum B v (a, b, w, 0), hwv,
    mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hA.sub (isSelfAdjoint_decompositionSum hB a b w
      ((mem_selfAdjointSubmodule 0).mp (zero_mem _)))
  · rw [map_sub, trace_decompositionSum hB a b hwv (map_zero _)]
    linear_combination -ha - hb
  · rw [LinearMap.sub_apply, decompositionSum_apply_self hB a b hwv (LinearMap.zero_apply v), hb,
      hw]
    abel
  · simp [decompositionSum_apply]

/-- The sum is a bijection onto the self-adjoint endomorphisms. -/
private theorem bijective_decompositionMap (hB : B.IsSymm) (hv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1) : Function.Bijective (decompositionMap hB v) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_, fun A ↦ ?_⟩
  · obtain ⟨a, b, w, T⟩ := p
    have h := congrArg Subtype.val hp
    rw [coe_decompositionMap_apply, Submodule.coe_zero] at h
    obtain ⟨rfl, rfl, hw, hT⟩ := eq_zero_of_decompositionSum_eq_zero hB hv hn
      (mem_orthogonal_iff.mp w.property v (Submodule.mem_span_singleton_self v)) T.property h
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext hw) (Subtype.ext hT)))
  · obtain ⟨a, b, w, T, hw, hT, h⟩ := exists_decompositionSum_eq hB hv hn A.property
    refine ⟨(a, b, ⟨w, mem_orthogonal_iff.mpr fun n hn ↦ ?_⟩, ⟨T, hT⟩),
      Subtype.ext ((coe_decompositionMap_apply hB _).trans h)⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hn
    rw [map_smul, LinearMap.smul_apply, hw, smul_zero]

/-- **The decomposition of the self-adjoint endomorphisms at a vector.** Let `B` be a symmetric
bilinear form on a vector space of finite dimension `n` over a field `K`, with `n ≠ 1` in `K`,
and let `v` be a vector with `B(v, v) ≠ 0`. The map

```text
(a, b, w, T) ↦ a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T
```

is a linear equivalence from the product of two copies of `K`, the orthogonal complement of `v`
and the traceless self-adjoint endomorphisms annihilating `v` onto the endomorphisms
self-adjoint for `B`. -/
noncomputable def prodEquivSelfAdjointSubmodule (hB : B.IsSymm) (hv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1) :
    (K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) ≃ₗ[K]
      B.selfAdjointSubmodule :=
  LinearEquiv.ofBijective (decompositionMap hB v) (bijective_decompositionMap hB hv hn)

/-- The value of `LinearMap.BilinForm.prodEquivSelfAdjointSubmodule` at `(a, b, w, T)` is the
endomorphism `a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T`. -/
@[simp]
theorem coe_prodEquivSelfAdjointSubmodule_apply (hB : B.IsSymm) (hv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1)
    (p : K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) :
    (prodEquivSelfAdjointSubmodule hB hv hn p : Module.End K V) =
      p.1 • (1 : Module.End K V) + p.2.1 • (B v).smulRight v +
        ((B v).smulRight (p.2.2.1 : V) + (B (p.2.2.1 : V)).smulRight v) + p.2.2.2 := by
  rw [prodEquivSelfAdjointSubmodule, LinearEquiv.ofBijective_apply, coe_decompositionMap_apply,
    decompositionSum_apply]

/-- **The dimension of the traceless self-adjoint endomorphisms annihilating a vector.** Let
`B` be a nondegenerate symmetric bilinear form on a vector space of finite dimension `n` over a
field `K`, with `n ≠ 1` in `K`, and let `v` be a vector with `B(v, v) ≠ 0`. The traceless
self-adjoint endomorphisms annihilating `v` make up a space of dimension
`n (n + 1) / 2 - (n + 1)`: the self-adjoint endomorphisms have dimension `n (n + 1) / 2`, and
they are the sum of this space, of two lines and of a copy of the orthogonal complement of
`v`. -/
theorem finrank_tracelessSelfAdjointSubmodule (hB : B.IsSymm) (hB' : B.Nondegenerate)
    (hv : B v v ≠ 0) (hn : (finrank K V : K) ≠ 1) :
    finrank K (B.tracelessSelfAdjointSubmodule v) =
      finrank K V * (finrank K V + 1) / 2 - (finrank K V + 1) := by
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  have h := (prodEquivSelfAdjointSubmodule hB hv hn).finrank_eq
  simp only [finrank_prod, finrank_self, finrank_selfAdjointSubmodule hB hB',
    finrank_orthogonal hB', finrank_span_singleton hv0] at h
  have hpos : 0 < finrank K V := finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv0⟩
  omega

end BilinForm

namespace IsOrthogonal

variable [FiniteDimensional K V] {e : V ≃ₗ[K] V}

/-- Conjugation by an equivalence `e` preserving the symmetric bilinear form `B` and fixing `v`
acts on the terms of the decomposition `LinearMap.BilinForm.prodEquivSelfAdjointSubmodule`: the
conjugate of `a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T` is the sum with the same `a` and
`b`, with `e w` in place of `w` and with the conjugate of `T` in place of `T`. -/
theorem conj_coe_prodEquivSelfAdjointSubmodule_apply (he : B.IsOrthogonal e) (hev : e v = v)
    (hB : B.IsSymm) (hv : B v v ≠ 0) (hn : (finrank K V : K) ≠ 1)
    (p : K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) :
    e.conj (BilinForm.prodEquivSelfAdjointSubmodule hB hv hn p : Module.End K V) =
      p.1 • (1 : Module.End K V) + p.2.1 • (B v).smulRight v +
        ((B v).smulRight (e p.2.2.1) + (B (e p.2.2.1)).smulRight v) + e.conj p.2.2.2 := by
  simp [he.conj_smulRight, hev, Module.End.one_eq_id, LinearEquiv.conj_id]

end IsOrthogonal

end Field

end LinearMap
