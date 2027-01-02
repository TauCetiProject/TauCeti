/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Operations

/-!
# The grading of a symmetric algebra

Let `M` be a module over a commutative semiring. Mathlib's `SymmetricAlgebra.gradedAlgebra`, in
`Mathlib/LinearAlgebra/SymmetricAlgebra/Grading.lean`, shows that the powers of the image of `M`
in its symmetric algebra, which are the homogeneous pieces `homogeneousSubmodule R M n`, grade
the symmetric algebra, without a freeness assumption on `M`. Thus every element of the symmetric
algebra has a unique finite decomposition into homogeneous terms. This file develops consequences
of that grading.

The degree-zero projection is the augmentation `SymmetricAlgebra.algebraMapInv`, which sends every
generator to zero. Hence the irrelevant ideal of elements with zero constant term is the kernel of
the augmentation, and it is a radical ideal over a reduced base, a prime ideal over a domain and
a maximal ideal over a field.

## Main results

* `projZeroRingHom_eq_algebraMap_comp_algebraMapInv`: the degree-zero projection is the
  augmentation.
* `toIdeal_irrelevant_eq_ker_algebraMapInv`: the irrelevant ideal is the kernel of the
  augmentation.
* `irrelevant_eq_span_ι`: over a ring the images of any spanning family generate the
  irrelevant ideal.
* `exists_forall_mem_of_forall_ι_mem_radical`: for a finite module, an ideal whose radical
  contains all generators contains every homogeneous element of large degree.
* `isRadical_toIdeal_irrelevant`: over a reduced base, the irrelevant ideal is radical.
* `isPrime_toIdeal_irrelevant` and `isMaximal_toIdeal_irrelevant`: over a domain, respectively a
  field, the irrelevant ideal is prime, respectively maximal.
* `isMaximal_ker_algebraMapInv`: over a field, the augmentation ideal is maximal.
* `Ideal.IsHomogeneous.le_ker_algebraMapInv`: over a field, a proper homogeneous ideal lies in the
  augmentation ideal.
* `sub_decompose_mem_wordFiltrationPrevious`: an element of degree at most `n` in the degree
  filtration agrees with its homogeneous component of degree `n` up to lower degree.
-/

public section

namespace TauCeti.SymmetricAlgebra

open Module

open scoped DirectSum

universe u v

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The degree-zero projection of a symmetric algebra is the augmentation
`SymmetricAlgebra.algebraMapInv`, followed by the inclusion of the scalars. -/
theorem projZeroRingHom_eq_algebraMap_comp_algebraMapInv :
    GradedRing.projZeroRingHom (homogeneousSubmodule R M) =
      (algebraMap R (SymmetricAlgebra R M)).comp
        ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R) :
          SymmetricAlgebra R M →+* R) := by
  ext m
  · rw [RingHom.comp_apply, GradedRing.projZeroRingHom_apply,
      DirectSum.decompose_of_mem_same _ (SetLike.algebraMap_mem_graded _ _)]
    simp [SymmetricAlgebra.algebraMap_leftInverse M m]
  · simp [DirectSum.decompose_of_mem_ne _ (ι_mem_homogeneousSubmodule R M m) one_ne_zero,
      SymmetricAlgebra.algebraMapInv_ι]

/-- The irrelevant ideal of a symmetric algebra, of the elements with zero degree-zero component,
is the kernel of the augmentation `SymmetricAlgebra.algebraMapInv`. -/
theorem toIdeal_irrelevant_eq_ker_algebraMapInv :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal =
      RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R) :
        SymmetricAlgebra R M →+* R) := by
  ext p
  rw [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker, RingHom.mem_ker,
    projZeroRingHom_eq_algebraMap_comp_algebraMapInv, RingHom.comp_apply,
    map_eq_zero_iff _ (SymmetricAlgebra.algebraMap_leftInverse M).injective, RingHom.coe_coe]

/-- The images of a spanning family generate the irrelevant ideal of the symmetric algebra. -/
theorem irrelevant_eq_span_ι {S N κ : Type*}
    [CommRing S] [AddCommMonoid N] [Module S N] (v : κ → N)
    (hv : Submodule.span S (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule S N)).toIdeal =
      Ideal.span (Set.range (_root_.SymmetricAlgebra.ι S N ∘ v)) := by
  let J := Ideal.span (Set.range (_root_.SymmetricAlgebra.ι S N ∘ v))
  let q := Ideal.Quotient.mkₐ S J
  let ε : SymmetricAlgebra S N →ₐ[S] S := _root_.SymmetricAlgebra.algebraMapInv
  let η := (Algebra.ofId S (_ ⧸ J)).comp ε
  have hgen (i : κ) : q (_root_.SymmetricAlgebra.ι S N (v i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hq : q = η := by
    apply _root_.SymmetricAlgebra.algHom_ext
    apply LinearMap.ext_on_range hv
    intro i
    -- The composed linear maps apply the underlying algebra homomorphisms to the generator.
    change q (_root_.SymmetricAlgebra.ι S N (v i)) = η (_root_.SymmetricAlgebra.ι S N (v i))
    dsimp only [η, ε]
    rw [hgen, AlgHom.comp_apply, _root_.SymmetricAlgebra.algebraMapInv_ι, map_zero]
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv]
  refine le_antisymm (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) (Ideal.span_le.mpr ?_)
  · have ha' : ε a = 0 := RingHom.mem_ker.mp ha
    rw [← Ideal.Quotient.mkₐ_eq_mk S J]
    simpa only [q, η, AlgHom.comp_apply, ha', map_zero] using DFunLike.congr_fun hq a
  · rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (_root_.SymmetricAlgebra.algebraMapInv_ι (v i))

variable {R M} in
/-- If every generator of the symmetric algebra of a finite module is nilpotent modulo an ideal,
then the ideal contains all homogeneous elements of large degree. -/
theorem exists_forall_mem_of_forall_ι_mem_radical [Module.Finite R M]
    {I : Ideal (SymmetricAlgebra R M)}
    (hI : ∀ x : M, _root_.SymmetricAlgebra.ι R M x ∈ I.radical) :
    ∃ d, ∀ j, d ≤ j → ∀ p ∈ homogeneousSubmodule R M j, p ∈ I := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let J := Ideal.span (Set.range (_root_.SymmetricAlgebra.ι R M ∘ b))
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := J) (J := I)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ hI (b i)))
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨d, fun j hj p hp ↦ hd (Ideal.pow_le_pow_right hj ?_)⟩
  rw [homogeneousSubmodule_eq_span_of_span R M b hb] at hp
  refine (Submodule.span_le (p := (J ^ j).restrictScalars R)).2 ?_ hp
  rintro _ ⟨l, rfl, rfl⟩
  simpa using Ideal.list_prod_mem_pow (I := J)
    (l := l.map fun i ↦ _root_.SymmetricAlgebra.ι R M (b i))
    (List.forall_mem_map.2 fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩)

variable {R M} in
/-- An element is in the irrelevant ideal exactly when its augmentation is zero. -/
theorem mem_irrelevant_iff_algebraMapInv_eq_zero {p : SymmetricAlgebra R M} :
    p ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule R M) ↔
      SymmetricAlgebra.algebraMapInv p = 0 := by
  rw [← HomogeneousIdeal.mem_iff, toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker,
    RingHom.coe_coe]

/-- Over a reduced base, the irrelevant ideal of a symmetric algebra is a radical ideal: the
quotient by it is the base ring. -/
theorem isRadical_toIdeal_irrelevant [IsReduced R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal.IsRadical := by
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective
    (SymmetricAlgebra.algebraMap_leftInverse M).surjective).2 ‹_›

/-- Over a domain, the irrelevant ideal of a symmetric algebra is prime: the quotient by it is the
base ring. -/
instance isPrime_toIdeal_irrelevant [IsDomain R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal.IsPrime := by
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv]
  exact RingHom.ker_isPrime _

/-- Over a field, the kernel of the augmentation `SymmetricAlgebra.algebraMapInv` of a symmetric
algebra, the augmentation ideal, is maximal: the quotient by it is the base field. -/
instance isMaximal_ker_algebraMapInv (K : Type*) [Field K] [Module K M] :
    (RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K M →ₐ[K] K) :
      SymmetricAlgebra K M →+* K)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (SymmetricAlgebra.algebraMap_leftInverse M).surjective

/-- Over a field, the irrelevant ideal of a symmetric algebra is maximal: the quotient by it is the
base field. -/
instance isMaximal_toIdeal_irrelevant (K : Type*) [Field K] [Module K M] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule K M)).toIdeal.IsMaximal := by
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv]
  infer_instance

variable {M} in
/-- Over a field, a proper homogeneous ideal of a symmetric algebra lies in the kernel of the
augmentation `SymmetricAlgebra.algebraMapInv`: every element of a proper homogeneous ideal has
zero constant term. -/
theorem _root_.Ideal.IsHomogeneous.le_ker_algebraMapInv {K : Type*} [Field K] [Module K M]
    {I : Ideal (SymmetricAlgebra K M)} (hI : I.IsHomogeneous (homogeneousSubmodule K M))
    (hI' : I ≠ ⊤) :
    I ≤ RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K M →ₐ[K] K) :
      SymmetricAlgebra K M →+* K) :=
  fun p hp ↦ by
    rw [RingHom.mem_ker]
    by_contra h0
    have h := hI 0 hp
    rw [← GradedRing.projZeroRingHom_apply, projZeroRingHom_eq_algebraMap_comp_algebraMapInv,
      RingHom.comp_apply] at h
    exact hI' (I.eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.2 h0).map _))

end TauCeti.SymmetricAlgebra

/-! ### Homogeneous components and the degree filtration -/

namespace TauCeti.SymmetricAlgebra

open TauCeti.Algebra

variable {R : Type*} {M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- **An element of degree at most `n` agrees with its degree-`n` component up to lower degree**:
if `p` lies in the `n`-th step of the degree filtration, the word filtration of the generators,
then `p` minus its homogeneous component of degree `n` has degree strictly less than `n`. In
degree zero this says that an element of degree zero is its own constant term. -/
theorem sub_decompose_mem_wordFiltrationPrevious {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ wordFiltration (SymmetricAlgebra.ι R M) n) :
    p - (DirectSum.decompose (homogeneousSubmodule R M) p n : SymmetricAlgebra R M) ∈
      wordFiltrationPrevious (SymmetricAlgebra.ι R M) n := by
  rw [wordFiltration_eq_iSup_pow] at hp
  refine Submodule.iSup_induction _ (motive := fun p ↦
    p - (DirectSum.decompose (homogeneousSubmodule R M) p n : SymmetricAlgebra R M) ∈
      wordFiltrationPrevious (SymmetricAlgebra.ι R M) n) hp ?_ (by simp) ?_
  · rintro ⟨i, hi⟩ x hx
    rcases hi.eq_or_lt with rfl | hlt
    · rw [DirectSum.decompose_of_mem_same _ hx, sub_self]
      exact zero_mem _
    · -- a component of degree `i < n` is already of degree at most `n - 1`
      rw [DirectSum.decompose_of_mem_ne _ hx hlt.ne, sub_zero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [wordFiltrationPrevious_succ]
      exact wordFiltration_mono _ (Nat.le_add_right i m) (range_pow_le_wordFiltration _ i hx)
  · intro x y hx hy
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, add_sub_add_comm]
    exact add_mem hx hy

end TauCeti.SymmetricAlgebra
