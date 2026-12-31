/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# Basic properties of quadratic maps

This file records elementary consequences of the quadratic-map axioms.

## Main definitions

* `QuadraticMap.codRestrict`: a quadratic map whose values lie in a submodule, regarded as
  taking values in that submodule.

## Main results

* `QuadraticMap.comp_id`: pulling a quadratic map back along the identity does not change it.
* `QuadraticMap.Anisotropic.comp`: injective pullback preserves anisotropy.
* `QuadraticMap.anisotropic_smul_iff`: scaling by a unit preserves anisotropy.
* `QuadraticMap.not_anisotropic_of_isSquare_neg_one`: when multiplication by `2` is injective on the
  source and `-1` is a square, two polar-orthogonal vectors with equal values, not both zero, make
  a quadratic map isotropic.
* `QuadraticMap.nontrivial_of_ne_zero`: the source of a nonzero quadratic map is nontrivial.
* `QuadraticMap.anisotropic_of_finrank_eq_one`: a nonzero quadratic map on a one-dimensional
  space is anisotropic.
* `QuadraticMap.exists_basis_apply_smul_eq_mul_sq_of_finrank_eq_one`: a nonzero quadratic form
  on a one-dimensional space has a basis `b` with `Q (x • b 0) = a * x ^ 2` for some `a ≠ 0`.
* `QuadraticMap.map_sum_of_pairwise_isOrtho`: a quadratic map is additive across a finite sum of
  pairwise `Q`-orthogonal vectors.
* `QuadraticMap.isRefl_polarBilin`: the polar bilinear map of any quadratic map is reflexive.
* `QuadraticMap.map_add_of_mem_ker_polarBilin`: a quadratic map is additive along the kernel of
  its polar form.
* `QuadraticMap.apply_smul_add_smul`: the value of a quadratic map at `a • x + b • y`.
* `QuadraticMap.apply_sub_smul_of_apply_eq_zero`: translation along an isotropic direction
  changes the value by the polar term alone.
* `QuadraticMap.apply_sub_smul_of_polar_eq_smul`: a reflection `x ↦ x - c • v`, for `c` with
  `polar Q x v = c • Q v`, preserves `Q`.
* `QuadraticMap.isSymm_polarBilin`: the polar bilinear form of a scalar-valued quadratic map is
  symmetric.
* `QuadraticMap.polar_smul_eq_self_of_mem_span_singleton`: if `polar Q u u' = 1`, a vector `z` of
  the line `⟨u⟩` is `polar Q u' z • u`.
* `QuadraticMap.polarBilin_smul`: the polar bilinear map commutes with scaling.
* `QuadraticMap.exists_isSymm_toQuadraticMap_eq`: when `2` is invertible, a quadratic form is given
  by a symmetric bilinear form.
* `QuadraticMap.polar_eq_two_nsmul_associated`: when `2` is invertible, the polar form is twice
  the associated bilinear map.
* `QuadraticMap.orthogonal_associated_eq_orthogonal_polarBilin`: when `2` is invertible, the
  associated and polar bilinear forms have the same orthogonal complements.
* `QuadraticMap.ext_of_span_range_eq_top`: agreement on a spanning linear image determines a
  quadratic map, giving uniqueness of scalar extensions.
* `QuadraticMap.comp_mem_span_range_comp`, `QuadraticMap.comp_mem_span_range_comp_iff`:
  precomposition with a linear map carries spans of quadratic maps into spans, and with a linear
  equivalence identifies them.
* `QuadraticMap.isInvariantBlock_setOf_eq_zero`: the zero set of a quadratic map is invariant
  under all scalars (`MulAction.IsInvariantBlock`), and over a linearly ordered ring so are the
  sublevel set `{x | Q x ≤ 0}` and the superlevel set `{x | 0 ≤ Q x}` of a quadratic form
  (`QuadraticForm.isInvariantBlock_setOf_nonpos`, `QuadraticForm.isInvariantBlock_setOf_nonneg`).
* `RingEquiv.congrPiQuadraticForm`: additive equivalence of coordinate quadratic forms induced by
  a ring isomorphism of scalars, preserving scalar multiplication and anisotropy.

## References

* Mathlib's `QuadraticMap.ofPolar` for codomain restriction.
-/

public section

namespace QuadraticMap

section CodRestrict

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Regard a quadratic map whose values lie in a submodule as taking values in that submodule.
Composing with the subtype inclusion recovers the original map. -/
def codRestrict (Q : QuadraticMap R M N) (P : Submodule R N) (h : ∀ x, Q x ∈ P) :
    QuadraticMap R M P :=
  ofPolar (fun x ↦ (⟨Q x, h x⟩ : P))
    (fun a x ↦ Subtype.ext (Q.map_smul a x))
    (fun x y z ↦ Subtype.ext (Q.polar_add_left x y z))
    (fun a x y ↦ Subtype.ext (Q.polar_smul_left a x y))

/-- Including a codomain-restricted value recovers the original value. -/
@[simp]
theorem coe_codRestrict_apply (Q : QuadraticMap R M N) (P : Submodule R N)
    (h : ∀ x, Q x ∈ P) (x : M) : (Q.codRestrict P h x : N) = Q x := (rfl)

/-- Composing codomain restriction with the subtype inclusion recovers the original map. -/
@[simp]
theorem subtype_compQuadraticMap_codRestrict (Q : QuadraticMap R M N) (P : Submodule R N)
    (h : ∀ x, Q x ∈ P) : P.subtype.compQuadraticMap (Q.codRestrict P h) = Q :=
  QuadraticMap.ext fun x ↦ by
    rw [LinearMap.compQuadraticMap_apply, Submodule.subtype_apply, coe_codRestrict_apply]

end CodRestrict

/-- The source of a nonzero quadratic map is nontrivial. -/
theorem nontrivial_of_ne_zero {S V N : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] [AddCommMonoid N] [Module S N] {Q : QuadraticMap S V N} (hQ : Q ≠ 0) :
    Nontrivial V := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hQ
  exact nontrivial_of_ne v 0 (fun h ↦ hv (by simp [h]))

/-- A nonzero quadratic map on a one-dimensional vector space is anisotropic. -/
theorem anisotropic_of_finrank_eq_one {K V N : Type*} [Field K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid N] [Module K N] {Q : QuadraticMap K V N}
    (hV : Module.finrank K V = 1) (hQ : Q ≠ 0) :
    Q.Anisotropic := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  intro v hv
  by_contra hv0
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hQ
  obtain ⟨x, hx⟩ := exists_smul_eq_of_finrank_eq_one hV hv0 w
  exact hw (by rw [← hx, Q.map_smul, hv, smul_zero, zero_apply])

/-- A nonzero quadratic form on a one-dimensional vector space has a basis `b` with
`Q (x • b 0) = a * x ^ 2` for some `a ≠ 0`. This is the rank-one case `m = 0` of the
normal form in SGA 7 II, Exposé XII, Proposition 1.2, over a field. -/
theorem exists_basis_apply_smul_eq_mul_sq_of_finrank_eq_one {K V : Type*} [Field K]
    [AddCommMonoid V] [Module K V] {Q : QuadraticForm K V} (hV : Module.finrank K V = 1)
    (hQ : Q ≠ 0) :
    ∃ (b : Module.Basis (Fin 1) K V) (a : K), a ≠ 0 ∧ ∀ x : K, Q (x • b 0) = a * x ^ 2 := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let b : Module.Basis (Fin 1) K V := Module.basisUnique (Fin 1) hV
  refine ⟨b, Q (b 0), ?_, fun x ↦ ?_⟩
  · intro h
    exact b.ne_zero 0 (anisotropic_of_finrank_eq_one hV hQ _ h)
  · rw [Q.map_smul, smul_eq_mul, pow_two, mul_comm]

/-- Pulling a quadratic map back along the identity does not change it. -/
@[simp]
theorem comp_id {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N) : Q.comp LinearMap.id = Q := by
  ext x
  rw [comp_apply, LinearMap.id_apply]

/-- An injective pullback of an anisotropic quadratic map is anisotropic. -/
theorem Anisotropic.comp {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] {Q : QuadraticMap R M N} (hQ : Q.Anisotropic)
    (f : P →ₗ[R] M) (hf : Function.Injective f) : (Q.comp f).Anisotropic := by
  intro x hx
  apply hf
  rw [map_zero]
  exact hQ _ hx

/-- Scaling a quadratic map by a unit does not change its anisotropy. -/
@[simp]
theorem anisotropic_smul_iff {S R M N : Type*} [Monoid S] [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [DistribMulAction S N] [SMulCommClass S R N] {a : S} (ha : IsUnit a)
    (Q : QuadraticMap R M N) :
    (a • Q).Anisotropic ↔ Q.Anisotropic := by
  simp only [Anisotropic, smul_apply, ha.smul_eq_zero]

/-- Let multiplication by `2` be injective on `M` and `-1 = i ^ 2` for some `i` in `R`. If
`Q u = Q v` and `polar Q u v = 0`, so that `Q` vanishes at `u + i v` and at `u - i v`, and `u` and
`v` are not both zero, then `Q` is isotropic. -/
theorem not_anisotropic_of_isSquare_neg_one {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (Q : QuadraticMap R M N)
    (h₂ : IsSMulRegular M (2 : R)) (hi : IsSquare (-1 : R)) {u v : M} (h0 : u ≠ 0 ∨ v ≠ 0)
    (hre : Q u = Q v) (him : polar Q u v = 0) : ¬Q.Anisotropic := by
  obtain ⟨i, hi⟩ := hi
  intro han
  have key (j : R) (hj : -1 = j * j) : u + j • v = 0 := han _ <| by
    rw [QuadraticMap.map_add Q, Q.map_smul, polar_smul_right, him, hre, ← hj]
    simp
  have hadd := key i hi
  have hsub := key (-i) (by rw [neg_mul_neg, hi])
  have hu : u = 0 := h₂.right_eq_zero_of_smul <| by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hsub
    rwa [← hsub, ← two_smul R] at hadd
  have hiu : IsUnit i := .of_mul_eq_one (-i) (by rw [mul_neg, ← hi, neg_neg])
  exact h0.elim (· hu) (· (hiu.smul_eq_zero.mp (by simpa only [hu, zero_add] using hadd)))

/-- For a pairwise `Q`-orthogonal family on a finite set `s`, `Q` is additive across
`∑ i ∈ s, u i`. -/
theorem map_sum_of_pairwise_isOrtho {R M P ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (Q : QuadraticMap R M P) (s : Finset ι) (u : ι → M)
    (hu : Set.Pairwise (s : Set ι) fun i j ↦ Q.IsOrtho (u i) (u j)) :
    Q (∑ i ∈ s, u i) = ∑ i ∈ s, Q (u i) := by
  classical
  have hcross : ∑ ij ∈ s.sym2 with ¬ij.IsDiag, polarSym2 Q (ij.map u) = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    induction ij using Sym2.ind with
    | mk i j =>
      have hij_mem := Finset.mem_sym2_iff.mp (Finset.mem_filter.mp hij).1
      have hij_ne : i ≠ j := by simpa using (Finset.mem_filter.mp hij).2
      exact (hu (hij_mem i (Sym2.mem_mk_left i j)) (hij_mem j (Sym2.mem_mk_right i j))
        hij_ne).polar_eq_zero
  rw [Q.map_sum, hcross, add_zero]

/-- The polar bilinear map of any quadratic map is reflexive. -/
theorem isRefl_polarBilin {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (Q : QuadraticMap R M P) : Q.polarBilin.IsRefl :=
  fun x y ↦ (polar_comm Q y x).trans

/-- A quadratic map is additive along its polar kernel: `Q (x + y) = Q x + Q y` as soon as `y` is
orthogonal to everything. -/
theorem map_add_of_mem_ker_polarBilin {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (Q : QuadraticMap R M P) (x : M) {y : M}
    (hy : y ∈ LinearMap.ker (polarBilin Q)) : Q (x + y) = Q x + Q y :=
  (isOrtho_polarBilin.mp (LinearMap.congr_fun hy x)).symm

/-- The value of a quadratic map at a linear combination of two vectors. -/
theorem apply_smul_add_smul {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (Q : QuadraticMap R M N) (a b : R) (x y : M) :
    Q (a • x + b • y) = (a * a) • Q x + (b * b) • Q y + (a * b) • polar Q x y := by
  obtain ⟨B, hB⟩ := Q.exists_companion
  have h : polar Q x y = B x y := by rw [polar, hB, sub_sub, add_sub_cancel_left]
  simp [h, hB, Q.map_smul, smul_smul, mul_comm]

/-- Along an isotropic direction, a quadratic map changes by the polar term alone. -/
theorem apply_sub_smul_of_apply_eq_zero {R M N : Type*} [CommSemiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Q : QuadraticMap R M N} {x : M} (hx : Q x = 0) (t : M) (c : R) :
    Q (t - c • x) = Q t - c • polar Q t x := by
  obtain ⟨B, hB⟩ := Q.exists_companion
  have hxx : B x x = 0 := by
    have h := hB x x
    rw [← two_smul R x, Q.map_smul, hx] at h
    simpa using h.symm
  have htx : polar Q t x = B t x := by simp [polar, hB, hx]
  apply eq_sub_iff_add_eq.mpr
  simpa [htx, Q.map_smul, hx, hxx] using (hB (t - c • x) (c • x)).symm

/-- **Reflections preserve a quadratic map.** If `polar Q x v = c • Q v`, then `Q` takes the same
value at `x` and at its image `x - c • v` under the reflection in `v`. -/
theorem apply_sub_smul_of_polar_eq_smul {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Q : QuadraticMap R M N} {x v : M} {c : R} (h : polar Q x v = c • Q v) :
    Q (x - c • v) = Q x := by
  rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, Q.map_smul, polar_smul_right, h]
  module

/-- The polar bilinear form of a scalar-valued quadratic map is symmetric. -/
theorem isSymm_polarBilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : LinearMap.BilinForm.IsSymm Q.polarBilin :=
  ⟨fun x y ↦ polar_comm Q x y⟩

/-- Flipping the arguments of a quadratic map's polar bilinear map preserves it. -/
@[simp]
theorem flip_polarBilin {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (Q : QuadraticMap R M P) : Q.polarBilin.flip = Q.polarBilin :=
  LinearMap.ext₂ fun x y ↦ polar_comm Q y x

/-- If `polar Q u u' = 1`, the coordinate of a vector of the line `⟨u⟩` is its polar pairing with
`u'`. -/
theorem polar_smul_eq_self_of_mem_span_singleton {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} {u u' z : M} (huu' : polar Q u u' = 1)
    (hz : z ∈ Submodule.span R {u}) : polar Q u' z • u = z := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp [polar_comm Q u', huu']

/-- The polar bilinear map of a scaled quadratic map is the scaled polar bilinear map. -/
@[simp]
theorem polarBilin_smul {S R M P : Type*} [Monoid S] [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [DistribMulAction S P] [SMulCommClass S R P]
    [SMulCommClass R S P] (s : S) (Q : QuadraticMap R M P) :
    (s • Q).polarBilin = s • Q.polarBilin :=
  LinearMap.ext₂ fun x y ↦ polar_smul (⇑Q) s x y

/-- When `2` is invertible, a quadratic form is given by a symmetric bilinear form. -/
theorem exists_isSymm_toQuadraticMap_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (Q : QuadraticForm R M) :
    ∃ B : LinearMap.BilinForm R M, LinearMap.IsSymm B ∧ B.toQuadraticMap = Q :=
  letI := h2.invertible
  ⟨_, QuadraticForm.associated_isSymm R Q, toQuadraticMap_associated R Q⟩

/-- When `2` is invertible, the polar form of a quadratic map is twice its associated bilinear
map. -/
theorem polar_eq_two_nsmul_associated {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Invertible (2 : Module.End R N)] (Q : QuadraticMap R M N)
    (x y : M) : polar Q x y = 2 • associated Q x y := by
  rw [← polarBilin_apply_apply, ← two_nsmul_associated R Q, LinearMap.smul_apply,
    LinearMap.smul_apply]

/-- When `2` is invertible, the associated bilinear form `associated Q` and the polar form
`polar Q = 2 • associated Q` have the same orthogonal complements: both mean `Q`-orthogonality. -/
theorem orthogonal_associated_eq_orthogonal_polarBilin {R M : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)
    (P : Submodule R M) :
    LinearMap.BilinForm.orthogonal (associated Q) P =
      LinearMap.BilinForm.orthogonal Q.polarBilin P := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, associated_isOrtho, isOrtho_polarBilin]

section SpanningImage

variable {R A M U D : Type*} [CommSemiring R] [CommSemiring A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid U] [Module R U] [Module A U]
  [AddCancelCommMonoid D] [Module A D]

/-- Two quadratic maps agree if their values coincide on the image of a linear map and that
image spans the domain over the scalars of the quadratic maps. -/
theorem ext_of_span_range_eq_top (f : M →ₗ[R] U)
    (hf : Submodule.span A (LinearMap.range f : Set U) = ⊤)
    {Q Q' : QuadraticMap A U D} (h : ∀ x, Q (f x) = Q' (f x)) : Q = Q' := by
  obtain ⟨B, hB⟩ := Q.exists_companion
  obtain ⟨B', hB'⟩ := Q'.exists_companion
  have hpair (x y : M) : B (f x) (f y) = B' (f x) (f y) := by
    have hxy := hB (f x) (f y)
    have hxy' := hB' (f x) (f y)
    simp only [← map_add, h] at hxy hxy'
    exact add_left_cancel (hxy.symm.trans hxy')
  have hcompanion : B = B' := by
    apply LinearMap.ext_on_range hf
    intro x
    exact LinearMap.ext_on_range hf (hpair x)
  apply QuadraticMap.ext
  intro x
  have hx : x ∈ Submodule.span A (LinearMap.range f : Set U) := hf ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨y, rfl⟩ := hx
    exact h y
  | zero => simp
  | add x y _ _ hx hy => rw [hB, hB', hx, hy, hcompanion]
  | smul a x _ hx => rw [Q.map_smul, Q'.map_smul, hx]

end SpanningImage

section Span

variable {R M N P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {Q : ι → QuadraticMap R N P}
  {Q' : QuadraticMap R N P}

/-- Precomposition with a linear map `f` is linear in the quadratic map, so it carries the span of
a family `Q` into the span of the precomposed family `Q ∘ f`. -/
theorem comp_mem_span_range_comp (f : M →ₗ[R] N) (hQ' : Q' ∈ Submodule.span R (Set.range Q)) :
    Q'.comp f ∈ Submodule.span R (Set.range fun i ↦ (Q i).comp f) := by
  induction hQ' using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    convert zero_mem (Submodule.span R (Set.range fun i ↦ (Q i).comp f)) using 1
    ext
    simp
  | add F G _ _ hF hG =>
    convert add_mem hF hG using 1
    ext
    simp
  | smul a F _ hF =>
    convert Submodule.smul_mem _ a hF using 1
    ext
    simp

/-- Precomposition with a linear equivalence `e` identifies spans of quadratic maps: `Q' ∘ e` lies
in the span of the `Q i ∘ e` exactly when `Q'` lies in the span of the `Q i`. -/
theorem comp_mem_span_range_comp_iff (e : M ≃ₗ[R] N) :
    Q'.comp (e : M →ₗ[R] N) ∈ Submodule.span R (Set.range fun i ↦ (Q i).comp (e : M →ₗ[R] N)) ↔
      Q' ∈ Submodule.span R (Set.range Q) := by
  refine ⟨fun h ↦ ?_, comp_mem_span_range_comp _⟩
  -- Precomposing with `e⁻¹` undoes the precomposition with `e`.
  have hcomp (F : QuadraticMap R N P) :
      (F.comp (e : M →ₗ[R] N)).comp (e.symm : N →ₗ[R] M) = F := by
    ext x
    simp
  simpa only [hcomp] using comp_mem_span_range_comp (e.symm : N →ₗ[R] M) h

end Span

/-- The zero set of a quadratic map is invariant under all scalars. -/
theorem isInvariantBlock_setOf_eq_zero {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N) :
    MulAction.IsInvariantBlock R {x | Q x = 0} := by
  rintro c _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  rw [Q.map_smul, hx, smul_zero]

end QuadraticMap

namespace QuadraticForm

section Order

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] [AddCommMonoid M]
  [Module R M] (Q : QuadraticForm R M)

/-- The sublevel set `{x | Q x ≤ 0}` of a quadratic form over a linearly ordered ring is
invariant under all scalars. -/
theorem isInvariantBlock_setOf_nonpos : MulAction.IsInvariantBlock R {x | Q x ≤ 0} := by
  rintro c _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  rw [Q.map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hx

/-- The superlevel set `{x | 0 ≤ Q x}` of a quadratic form over a linearly ordered ring is
invariant under all scalars. -/
theorem isInvariantBlock_setOf_nonneg : MulAction.IsInvariantBlock R {x | 0 ≤ Q x} := by
  rintro c _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  rw [Q.map_smul, smul_eq_mul]
  exact mul_nonneg (mul_self_nonneg c) hx

end Order

end QuadraticForm

namespace RingEquiv

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (ι : Type*)

/-- Auxiliary pushforward of a coordinate quadratic form along a ring isomorphism. -/
private def mapPiQuadraticForm (e : R ≃+* S) (Q : QuadraticForm R (ι → R)) :
    QuadraticForm S (ι → S) where
  toFun x := e (Q (e.symm ∘ x))
  toFun_smul a x := by
    have hsmul : e.symm ∘ (a • x) = e.symm a • (e.symm ∘ x) :=
      funext fun i ↦ map_mul e.symm a (x i)
    rw [hsmul, Q.map_smul, smul_eq_mul, map_mul, map_mul, e.apply_symm_apply, smul_eq_mul]
  exists_companion' := by
    obtain ⟨B, hB⟩ := Q.exists_companion'
    simp only [QuadraticMap.toFun_eq_coe] at hB
    refine ⟨LinearMap.mk₂ S (fun x y ↦ e (B (e.symm ∘ x) (e.symm ∘ y)))
      (fun x y z ↦ ?_) (fun c x y ↦ ?_) (fun x y z ↦ ?_) (fun c x y ↦ ?_), fun x y ↦ ?_⟩
    · have h : e.symm ∘ (x + y) = e.symm ∘ x + e.symm ∘ y :=
        funext fun i ↦ map_add e.symm (x i) (y i)
      rw [h, LinearMap.map_add₂, map_add]
    · have h : e.symm ∘ (c • x) = e.symm c • (e.symm ∘ x) :=
        funext fun i ↦ map_mul e.symm c (x i)
      rw [h, LinearMap.map_smul₂, smul_eq_mul, map_mul, e.apply_symm_apply, smul_eq_mul]
    · have h : e.symm ∘ (y + z) = e.symm ∘ y + e.symm ∘ z :=
        funext fun i ↦ map_add e.symm (y i) (z i)
      rw [h, map_add, map_add]
    · have h : e.symm ∘ (c • y) = e.symm c • (e.symm ∘ y) :=
        funext fun i ↦ map_mul e.symm c (y i)
      rw [h, map_smul, smul_eq_mul, map_mul, e.apply_symm_apply, smul_eq_mul]
    · have h : e.symm ∘ (x + y) = e.symm ∘ x + e.symm ∘ y :=
        funext fun i ↦ map_add e.symm (x i) (y i)
      simp only [h, hB, map_add, LinearMap.mk₂_apply]

/-- A ring isomorphism `R ≃+* S` transports quadratic forms on `ι → R` additively to quadratic
forms on `ι → S` by acting coordinatewise on inputs via `e.symm` and on values via `e`. -/
def congrPiQuadraticForm (e : R ≃+* S) :
    QuadraticForm R (ι → R) ≃+ QuadraticForm S (ι → S) where
  toFun := mapPiQuadraticForm ι e
  invFun := mapPiQuadraticForm ι e.symm
  left_inv Q := QuadraticMap.ext fun x ↦ by simp [mapPiQuadraticForm, Function.comp_def]
  right_inv Q := QuadraticMap.ext fun x ↦ by simp [mapPiQuadraticForm, Function.comp_def]
  map_add' Q₁ Q₂ := QuadraticMap.ext fun x ↦ by simp [mapPiQuadraticForm]

/-- Evaluating the transported coordinate quadratic form applies `e.symm` to the coordinates and
`e` to the output. -/
@[simp]
theorem congrPiQuadraticForm_apply (e : R ≃+* S) (Q : QuadraticForm R (ι → R)) (x : ι → S) :
    e.congrPiQuadraticForm ι Q x = e (Q (e.symm ∘ x)) := (rfl)

/-- Transporting a scalar multiple of a coordinate quadratic form scales by the image scalar. -/
@[simp]
theorem congrPiQuadraticForm_smul (e : R ≃+* S) (a : R) (Q : QuadraticForm R (ι → R)) :
    e.congrPiQuadraticForm ι (a • Q) = e a • e.congrPiQuadraticForm ι Q :=
  QuadraticMap.ext fun x ↦ by simp

/-- The identity ring isomorphism induces the identity equivalence on coordinate quadratic forms. -/
@[simp]
theorem congrPiQuadraticForm_refl :
    (RingEquiv.refl R).congrPiQuadraticForm ι = AddEquiv.refl (QuadraticForm R (ι → R)) := by
  ext Q x
  rfl

/-- Inverting the ring isomorphism inverts the equivalence on coordinate quadratic forms. -/
@[simp]
theorem congrPiQuadraticForm_symm (e : R ≃+* S) :
    (e.congrPiQuadraticForm ι).symm = e.symm.congrPiQuadraticForm ι :=
  AddEquiv.ext fun _ ↦ QuadraticMap.ext fun _ ↦ rfl

/-- Composing ring isomorphisms composes the induced equivalences on coordinate quadratic forms. -/
@[simp]
theorem congrPiQuadraticForm_trans {T : Type*} [CommSemiring T] (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (e₁.trans e₂).congrPiQuadraticForm ι =
      (e₁.congrPiQuadraticForm ι).trans (e₂.congrPiQuadraticForm ι) :=
  AddEquiv.ext fun _ ↦ QuadraticMap.ext fun _ ↦ rfl

private theorem anisotropic_congrPiQuadraticForm {ι : Type*} (e : R ≃+* S)
    {Q : QuadraticForm R (ι → R)} (hQ : Q.Anisotropic) :
    (e.congrPiQuadraticForm ι Q).Anisotropic := by
  intro x hx
  rw [congrPiQuadraticForm_apply] at hx
  replace hx : Q (e.symm ∘ x) = 0 := e.injective (hx.trans (map_zero e).symm)
  funext i
  exact e.symm.injective
    ((congrFun (hQ (e.symm ∘ x) hx) i).trans (map_zero e.symm).symm)

/-- Transporting a coordinate quadratic form along a ring isomorphism preserves and reflects
anisotropy. -/
@[simp]
theorem anisotropic_congrPiQuadraticForm_iff {ι : Type*} (e : R ≃+* S)
    (Q : QuadraticForm R (ι → R)) :
    (e.congrPiQuadraticForm ι Q).Anisotropic ↔ Q.Anisotropic :=
  ⟨fun h ↦ by
    simpa [← congrPiQuadraticForm_symm] using anisotropic_congrPiQuadraticForm e.symm h,
    anisotropic_congrPiQuadraticForm e⟩

end CommSemiring

end RingEquiv
