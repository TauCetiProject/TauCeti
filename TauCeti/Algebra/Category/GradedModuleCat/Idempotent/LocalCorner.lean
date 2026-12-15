/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.SimpleFamily
public import TauCeti.RingTheory.Idempotents.Corner.Local
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Graded simple modules detected by degree-zero idempotents with local corner

Let `A` be a graded algebra with homogeneous pieces `𝒜 : ℤ → Submodule k A`, and let `f` be an
idempotent of the degree-zero subring `A₀` whose corner `f A₀ f` is a local ring, for instance a
primitive idempotent of an Artinian `A₀`. If two simple graded modules `S` and `T` are both not
killed by `f`, then they are isomorphic up to an internal shift: choosing homogeneous vectors
`s ∈ f S` and `t ∈ f T`, the annihilators of `s` and `t` agree, so `a • s ↦ a • t` is a graded
isomorphism `S ≅ T{d}`. In the language of projective covers, `f` is the idempotent of the graded
projective cover `A f` of the simple module `S`, and the simple head of `A f` is unique up to
shift; no finiteness of `A` itself is needed.

When `A₀` is Artinian, `1` is a sum of orthogonal primitive idempotents of `A₀`. Every nonzero
module is then not killed by one of them, so a family of simple graded modules which are pairwise
non-isomorphic up to shift is separated by degree-zero idempotents: the `i`th idempotent acts
nontrivially on the `i`th module and by zero on all others. This applies to graded algebras with
finite-dimensional degree-zero piece, such as quiver Hecke algebras, which are not
finite-dimensional.

## Main results

* `SetLike.GradeZero.isArtinianRing_of_finite`: a finite-dimensional degree-zero part is
  Artinian.
* `TauCeti.GradedModuleCat.nonempty_iso_shiftObj_of_smul_ne_zero`: two simple graded modules not
  killed by a degree-zero idempotent with local corner are isomorphic up to shift.
* `TauCeti.GradedModuleCat.exists_isPrimitiveIdempotent_smul_ne_zero_and_pairwise_smul_eq_zero`:
  over an Artinian degree-zero part, simple graded modules pairwise non-isomorphic up to shift are
  separated by primitive degree-zero idempotents.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their degree shifts.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, Graduate Texts in
  Mathematics 13, Springer (1992), Chapter 7, for projective covers given by idempotents with
  local corner rings.
-/

public section

noncomputable section

namespace IsIdempotentElem

variable {R : Type*} [Ring R] {e : R}

/-- **An idempotent with local corner sees a unit in `w` or in `1 - w`.** If the corner `eRe` is a
local ring, then for every `w` one of the compressions `e w e` and `e (1 - w) e` has a left inverse
against `e`. -/
theorem exists_mul_mul_mul_eq_or (he : IsIdempotentElem e) [IsLocalRing he.Corner] (w : R) :
    (∃ v, v * (e * w * e) = e) ∨ ∃ v, v * (e * (1 - w) * e) = e := by
  have hsum : he.compress w + he.compress (1 - w) = 1 := by
    rw [← compress_add, add_sub_cancel, compress_one]
  refine (IsLocalRing.isUnit_or_isUnit_of_add_one hsum).imp ?_ ?_ <;>
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    refine ⟨v.val, ?_⟩
    simpa only [Corner.val_mul, val_compress, Corner.val_one] using congrArg Subtype.val hv

end IsIdempotentElem

namespace SetLike.GradeZero

/-- **The degree-zero part of a graded algebra is Artinian when it is finite** over an Artinian
base ring, for instance finite-dimensional over a field. -/
theorem isArtinianRing_of_finite {ι R A : Type*} [AddMonoid ι] [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    [Module.Finite R (𝒜 0)] : IsArtinianRing (𝒜 0) := by
  have : Module.Finite R (subalgebra 𝒜) := inferInstanceAs (Module.Finite R (𝒜 0))
  have : IsArtinianRing (subalgebra 𝒜) := IsArtinianRing.of_finite R _
  exact this

end SetLike.GradeZero

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] in
/-- A degree-zero element `f` that does not kill a graded module `M` fixes a nonzero homogeneous
vector, when `f` is idempotent: some homogeneous component `f • xₚ` of `f • x` is nonzero. -/
theorem exists_mem_piece_smul_eq_self_ne_zero {f : A} (hf : IsIdempotentElem f) (hf₀ : f ∈ 𝒜 0)
    {M : GradedModuleCat.{uA} 𝒜} {x : M} (hx : f • x ≠ 0) :
    ∃ p, ∃ s ∈ M.grading.piece p, f • s = s ∧ s ≠ 0 := by
  by_contra! h
  refine hx ?_
  clear hx
  induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => exact smul_zero f
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  | @homogeneous p x =>
    have hmem : f • (x : M) ∈ M.grading.piece p := by
      simpa using SetLike.GradedSMul.smul_mem (B := M.grading.piece) hf₀ x.property
    exact h p _ hmem (by rw [smul_smul, hf.eq])

variable {f : 𝒜 0} (hf : IsIdempotentElem f) [IsLocalRing hf.Corner]
include hf

/-- **Vectors fixed by an idempotent with local corner have comparable annihilators.** Let `f` be
an idempotent of `A₀` whose corner `f A₀ f` is local, and let `s ∈ M` and `t ∈ T` be nonzero
homogeneous vectors fixed by `f`, with `T` a simple graded module. Then every element of `A` that
kills `s` kills `t`. -/
theorem smul_eq_zero_of_smul_eq_zero {M T : GradedModuleCat.{uA} 𝒜} [Simple T] {s : M} {t : T}
    {a b : ℤ} (hs : s ∈ M.grading.piece a) (hfs : (f : A) • s = s) (hs₀ : s ≠ 0)
    (ht : t ∈ T.grading.piece b) (hft : (f : A) • t = t) (ht₀ : t ≠ 0) {x : A}
    (hx : x • s = 0) : x • t = 0 := by
  classical
  -- Otherwise a homogeneous `y` with `y • s = 0` and `y • t ≠ 0` gives, as `T` is simple, a
  -- degree-zero `z = c y` with `z • s = 0` and `z • t = t`. In the local corner either `f z f` or
  -- `f (1 - z) f` has a left inverse against `f`, which forces `s = 0` or `t = 0`.
  by_contra hxt
  -- Some homogeneous component `y` of `x` does not kill `t`; it kills `s`, being the
  -- degree-`(p + a)` component of `x • s = 0`.
  obtain ⟨p, hp⟩ : ∃ p, (DirectSum.decompose 𝒜 x p : A) • t ≠ 0 := by
    by_contra! h
    refine hxt ?_
    rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_smul]
    exact Finset.sum_eq_zero fun p _ => h p
  set y : A := ↑(DirectSum.decompose 𝒜 x p)
  have hy : y ∈ 𝒜 p := (DirectSum.decompose 𝒜 x p).property
  have hys : y • s = 0 := by
    rw [← DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 M.grading.piece hs, hx]
    simp
  -- As `T` is simple, `y • t` generates it: `c • (y • t) = t` for some `c` of degree `-p`.
  have hyt : y • t ∈ T.grading.piece (p + b) := by
    simpa using SetLike.GradedSMul.smul_mem (B := T.grading.piece) hy ht
  obtain ⟨c, hc, hct⟩ := exists_mem_smul_eq hyt hp ht
  have hz : c * y ∈ 𝒜 0 := by
    have h := SetLike.GradedMul.mul_mem hc hy
    rwa [show b - (p + b) + p = 0 by omega] at h
  let z : 𝒜 0 := ⟨c * y, hz⟩
  have hzs : (z : A) • s = 0 := by rw [mul_smul, hys, smul_zero]
  have hzt : (z : A) • t = t := by rw [mul_smul, hct]
  rcases hf.exists_mul_mul_mul_eq_or z with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine hs₀ ?_
    rw [← hfs, ← congrArg Subtype.val hu]
    simp only [SetLike.GradeZero.coe_mul, mul_smul, hfs, hzs, smul_zero]
  · refine ht₀ ?_
    rw [← hft, ← congrArg Subtype.val hu]
    have h1 : ((1 - z : 𝒜 0) : A) • t = 0 := by
      rw [show ((1 - z : 𝒜 0) : A) = 1 - (z : A) from rfl, sub_smul, one_smul, hzt, sub_self]
    simp only [SetLike.GradeZero.coe_mul, mul_smul, hft, h1, smul_zero]

/-- **Simple graded modules not killed by an idempotent with local corner are isomorphic up to
shift.** Let `f` be an idempotent of the degree-zero subring `A₀` whose corner `f A₀ f` is a local
ring. If neither of the simple graded modules `S` and `T` is killed by `f`, then `S ≅ T{d}` for
some `d`. The isomorphism sends `a • s` to `a • t` for nonzero homogeneous vectors `s` and `t`
fixed by `f`. -/
theorem nonempty_iso_shiftObj_of_smul_ne_zero {S T : GradedModuleCat.{uA} 𝒜} [Simple S] [Simple T]
    {x : S} {y : T} (hx : (f : A) • x ≠ 0) (hy : (f : A) • y ≠ 0) :
    ∃ d, Nonempty (S ≅ T.shiftObj d) := by
  have hf' : IsIdempotentElem (f : A) := SetLike.GradeZero.isIdempotentElem_coe.2 hf
  obtain ⟨a, s, hs, hfs, hs₀⟩ := exists_mem_piece_smul_eq_self_ne_zero hf' f.property hx
  obtain ⟨b, t, ht, hft, ht₀⟩ := exists_mem_piece_smul_eq_self_ne_zero hf' f.property hy
  -- Both modules are cyclic on these vectors, with the same annihilator.
  have hπs : Function.Surjective (LinearMap.toSpanSingleton A S s) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
    exact span_singleton_eq_top hs hs₀
  have hπt : Function.Surjective (LinearMap.toSpanSingleton A T t) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
    exact span_singleton_eq_top ht ht₀
  have hker : LinearMap.ker (LinearMap.toSpanSingleton A S s) =
      LinearMap.ker (LinearMap.toSpanSingleton A T t) := by
    ext c
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact ⟨smul_eq_zero_of_smul_eq_zero hf hs hfs hs₀ ht hft ht₀,
      smul_eq_zero_of_smul_eq_zero hf ht hft ht₀ hs hfs hs₀⟩
  let e : S ≃ₗ[A] T := ((LinearMap.toSpanSingleton A S s).quotKerEquivOfSurjective hπs).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    (LinearMap.toSpanSingleton A T t).quotKerEquivOfSurjective hπt
  have he (c : A) : e (c • s) = c • t := by
    have h1 : ((LinearMap.toSpanSingleton A S s).quotKerEquivOfSurjective hπs).symm s =
        Submodule.Quotient.mk 1 :=
      (LinearEquiv.symm_apply_eq _).2 (by simp)
    rw [map_smul]
    simp [e, h1]
  refine ⟨a - b, ⟨isoMk (N := T.shiftObj (a - b)) e fun p z => ?_⟩⟩
  rw [mem_shiftObj_piece_iff]
  constructor
  · intro hz
    obtain ⟨c, hc, rfl⟩ := exists_mem_smul_eq hs hs₀ hz
    have h := SetLike.GradedSMul.smul_mem (B := T.grading.piece) hc ht
    rw [he]
    rwa [vadd_eq_add, show p - a + b = p - (a - b) by omega] at h
  · intro hz
    obtain ⟨c, hc, hct⟩ := exists_mem_smul_eq ht ht₀ hz
    have hcz : c • s = z := e.injective (by rw [he, hct])
    have h := SetLike.GradedSMul.smul_mem (B := S.grading.piece) hc hs
    rwa [vadd_eq_add, show p - (a - b) - b + a = p by omega, hcz] at h

omit hf in
/-- **Primitive degree-zero idempotents separate simple graded modules up to shift.** If the
degree-zero subring `A₀` is Artinian, for instance finite-dimensional over a field, then for a
family of simple graded modules `Sᵢ`, pairwise non-isomorphic up to shift, there are primitive
idempotents `eᵢ` of `A₀` such that `eᵢ` does not kill `Sᵢ` and kills `Sⱼ` for `j ≠ i`. The algebra
`A` itself need not be finite-dimensional. -/
theorem exists_isPrimitiveIdempotent_smul_ne_zero_and_pairwise_smul_eq_zero
    [IsArtinianRing (𝒜 0)] {ι : Type*} (S : ι → GradedModuleCat.{uA} 𝒜) [∀ i, Simple (S i)]
    (hS : Pairwise fun i j => ∀ d, IsEmpty (S i ≅ (S j).shiftObj d)) :
    ∃ e : ι → 𝒜 0, (∀ i, IsPrimitiveIdempotent (e i)) ∧ (∀ i, ∃ x : S i, (e i : A) • x ≠ 0) ∧
      Pairwise fun i j => ∀ x : S j, (e i : A) • x = 0 := by
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (𝒜 0)
  -- Since `∑ⱼ eⱼ = 1`, some `eⱼ` does not kill the nonzero module `Sᵢ`.
  have key (i : ι) : ∃ j, ∃ x : S i, (e j : A) • x ≠ 0 := by
    have : Nontrivial (S i) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact Simple.not_isZero (S i) (isZero_of_subsingleton (S i))
    obtain ⟨x, hx⟩ := exists_ne (0 : S i)
    by_contra! h
    refine hx ?_
    have hsum : ∑ j, (e j : A) = 1 := by
      rw [← Submodule.coe_sum, he.complete]
      rfl
    rw [← one_smul A x, ← hsum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => h j x
  choose j x hx using key
  refine ⟨fun i => e (j i), fun i => hprim _, fun i => ⟨x i, hx i⟩, fun i i' hii' y => ?_⟩
  by_contra hy
  have := (hprim (j i)).isLocalRing_corner
  obtain ⟨d, ⟨φ⟩⟩ := nonempty_iso_shiftObj_of_smul_ne_zero (hprim (j i)).isIdempotentElem (hx i) hy
  exact (hS hii' d).false φ

end TauCeti.GradedModuleCat
