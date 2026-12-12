/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The grading of a symmetric algebra

Let `M` be a module over a commutative semiring. The powers of the image of `M` in its symmetric
algebra are not merely a spanning family: they form an internal direct sum. Thus every element of
the symmetric algebra has a unique finite decomposition into homogeneous terms.

Consequently a map out of the symmetric algebra can be studied degree by degree: it is determined
by its restrictions to the homogeneous pieces, so two such maps agreeing on all of them agree, and
if it carries each piece into a corresponding summand of an internal decomposition of its target,
then it is injective as soon as all of those restrictions are.

Directness comes from the universal property: the external direct sum of the homogeneous pieces is
again a commutative algebra, so sending a generator to its degree-one copy produces an algebra map
splitting the recomposition map. No freeness of `M` is needed. This argument follows Mathlib's
`TensorAlgebra.gradedAlgebra`, in `Mathlib/LinearAlgebra/TensorAlgebra/Grading.lean`, which grades
the tensor algebra the same way.

The degree-zero projection is the augmentation `SymmetricAlgebra.algebraMapInv`, which sends every
generator to zero. Hence the irrelevant ideal of elements with zero constant term is the kernel of
the augmentation, and it is a radical ideal over a reduced base, a prime ideal over a domain and
a maximal ideal over a field.

## Main results

* `gradedAlgebra`: the homogeneous pieces grade the symmetric algebra, so in particular they
  decompose it.
* `toIdeal_irrelevant_eq_ker_algebraMapInv`: the irrelevant ideal is the kernel of the
  augmentation.
* `irrelevant_eq_span_ι`: over a ring the images of any spanning family generate the
  irrelevant ideal.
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

/-- A version of `SymmetricAlgebra.ι` that maps directly into the graded structure. This is
primarily an auxiliary construction used to provide `gradedAlgebra`. -/
noncomputable def GradedAlgebra.ι : M →ₗ[R] ⨁ n, homogeneousSubmodule R M n :=
  DirectSum.lof R ℕ (fun n ↦ homogeneousSubmodule R M n) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ (ι_mem_homogeneousSubmodule R M)

/-- The defining formula for `GradedAlgebra.ι`. -/
theorem GradedAlgebra.ι_apply (m : M) :
    GradedAlgebra.ι R M m = DirectSum.of (fun n ↦ homogeneousSubmodule R M n) 1
      ⟨SymmetricAlgebra.ι R M m, ι_mem_homogeneousSubmodule R M m⟩ :=
  (rfl)

/-- A symmetric algebra is graded by its homogeneous pieces, without a freeness assumption on `M`.
This supplies both the canonical decomposition and the multiplicative graded-algebra API. -/
noncomputable instance gradedAlgebra : GradedAlgebra (homogeneousSubmodule R M) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (GradedAlgebra.ι R M))
    (by
      ext m
      simp only [LinearMap.coe_comp, LinearMap.coe_ofClass, AlgHom.coe_comp, Function.comp_apply,
        SymmetricAlgebra.lift_ι_apply, GradedAlgebra.ι_apply, DirectSum.coeAlgHom_of,
        AlgHom.coe_id, id_eq])
    -- A homogeneous element is a sum of products of `n` generators, so induction on the power
    -- reduces to the degree-one case.
    fun n x ↦ by
      obtain ⟨x, hx⟩ := x
      dsimp only [DirectSum.lof_eq_of]
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap r => rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
      | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
      | mem_mul m hm i x hx ih =>
          obtain ⟨_, rfl⟩ := hm
          rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, GradedAlgebra.ι_apply,
            DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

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
