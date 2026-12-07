/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso

/-!
# The canonical truncations of a DG right module

Let `(𝒜, d)` be a differential graded algebra concentrated in nonpositive cohomological degrees,
`𝒜 n = 0` for `n > 0`, such as the chains `C_*(Ω_b B)` on the Moore loops of a space read
cohomologically through `C^{-n} = C_n`. For a DG right module `M` over it and an integer `m`, the
**canonical truncation** `τ^{≤ m} M` (`TauCeti.DGRightModuleCat.truncLE`) consists of the
elements of `M` whose homogeneous components vanish above degree `m` and whose degree-`m`
component is a cycle: it is `M^p` in degrees `p < m`, the cycles `Z^m(M)` in degree `m` and `0`
above. In the homological grading of chains it is the truncation `τ_{≥ k}` with `k = -m`, which
keeps the chains of degree `> k` and the cycles of degree `k`.

As a cochain complex this is the canonical truncation of complexes (Mathlib's
`CochainComplex.truncLE` is the corresponding construction in an abelian category). The point of
this file is that, over a nonpositively graded algebra, it is a **sub-DG module**: acting by an
element of negative degree lowers degrees, and an element `a` of degree `0` has `d a = 0` for
degree reasons, so by the Leibniz rule it sends a cycle of degree `m` to a cycle of degree `m`
(`TauCeti.DGRightModuleCat.truncLESubmodule` is a right submodule). Its inclusion
`TauCeti.DGRightModuleCat.ιTruncLE` is a morphism of DG right modules, and

* it is injective on cohomology (`TauCeti.DGRightModuleCat.injective_cohomologyMap_ιTruncLE`),
  and every class of `M` of degree `p ≤ m` is the image of a class of `τ^{≤ m} M` of degree `p`
  (`TauCeti.DGRightModuleCat.exists_cohomologyMap_ιTruncLE_eq`), so it induces
  `H^p(τ^{≤ m} M) ≅ H^p(M)` for `p ≤ m`;
* `τ^{≤ m} M` itself vanishes in degrees `p > m`
  (`TauCeti.DGRightModuleCat.truncLE_grading_eq_bot`), so its cohomology vanishes there
  (`TauCeti.DGRightModuleCat.cohomologyGrading_truncLE_eq_bot`);
* when the cohomology of `M` vanishes above `m` the inclusion is a quasi-isomorphism
  (`TauCeti.DGRightModuleCat.isQuasiIso_ιTruncLE`);
* when `M` has zero differential, so does `τ^{≤ m} M`
  (`TauCeti.DGRightModuleCat.truncLE_differential_eq_zero`), and the inclusion is bijective in
  degrees `p ≤ m` (`TauCeti.DGRightModuleCat.bijective_toCochainMap_ιTruncLE_f`);
* when `M` vanishes above `m`, the inclusion `τ^{≤ m} M ⟶ M` is an isomorphism
  (`TauCeti.DGRightModuleCat.isIso_ιTruncLE_of_grading_eq_bot`).

The truncation is functorial: a morphism `f` restricts to `τ^{≤ m} f`
(`TauCeti.DGRightModuleCat.truncLEMap`), so that `τ^{≤ m}` is an endofunctor
(`TauCeti.DGRightModuleCat.truncLEFunctor`) with the inclusions as a natural transformation
(`TauCeti.DGRightModuleCat.ιTruncLENatTrans`), and it preserves quasi-isomorphisms
(`TauCeti.DGRightModuleCat.isQuasiIso_truncLEMap`), since `H^p(τ^{≤ m} M)` is `H^p(M)` for `p ≤ m`
and zero above. So it can be lifted along the localization to the derived category; this is done
in `TauCeti.Algebra.Homology.DG.Module.Right.Derived.Truncation`.

The truncations increase with `m` (`TauCeti.DGRightModuleCat.truncLESubmodule_mono`, with the
morphisms `TauCeti.DGRightModuleCat.truncLEInclusion` between them) and exhaust `M`
(`TauCeti.DGRightModuleCat.iSup_truncLESubmodule`), every finite set of elements lying in one of
them (`TauCeti.DGRightModuleCat.exists_forall_mem_truncLESubmodule`): every DG module over such an
algebra is the directed union of sub-DG modules whose cohomology is bounded above, that is,
homologically bounded below. This reduces statements about DG local systems with cohomology
bounded on one side, proved through convergent spectral sequences, to arbitrary DG local systems,
by passing to the directed colimit (`TauCeti.Algebra.Homology.DG.Twisted.RowFinite.DirectedUnion`
does this for twisted complexes). A natural transformation between functors of DG right modules
that pass to this directed colimit is an isomorphism as soon as it is one on the modules with
cohomology bounded above
(`TauCeti.DGRightModuleCat.isIso_app_of_forall_cohomologyGrading_eq_bot`).

The hypothesis on `𝒜` cannot be dropped: over the graded algebra `R[t]` with `t` of degree `1`
and zero differential, acting freely on itself, the cycle `1` of degree `0` lies in `τ^{≤ 0}`
while `1 · t = t` has degree `1`. For the chains on Moore loops the hypothesis is
`TauCeti.cubicalChainGrading_eq_bot`.

The canonical truncation from the other side is a quotient. The **quotient truncation**
`τ^{≥ m} M` (`TauCeti.DGRightModuleCat.truncGE`) is the quotient of `M` by the elements whose
components vanish above degree `m` and whose degree-`m` component is a coboundary
(`TauCeti.DGRightModuleCat.truncGEKer`): it is `0` in degrees `p < m`, the cokernel
`M^m / B^m(M)` of the differential in degree `m` and `M^p` above. In the homological grading of
chains it is the truncation `τ_{≤ k}` with `k = -m`. As a cochain complex it is the canonical
truncation of complexes, Mathlib's `CochainComplex.truncGE` with its projection
`CochainComplex.πTruncGE` in an abelian category. Over a nonpositively graded algebra the
kernel is a sub-DG module, for the same reason as above: an element `a` of degree `0` is a cycle,
so it sends a coboundary `d z` of degree `m` to the coboundary `d (z a)`. The projection
`TauCeti.DGRightModuleCat.πTruncGE` is a morphism of DG right modules, and

* it induces `H^p(M) ≅ H^p(τ^{≥ m} M)` for `p ≥ m`
  (`TauCeti.DGRightModuleCat.exists_cohomologyMap_πTruncGE_eq`,
  `TauCeti.DGRightModuleCat.cohomologyMap_πTruncGE_eq_zero_iff`);
* `τ^{≥ m} M` vanishes in degrees `p < m` (`TauCeti.DGRightModuleCat.truncGE_grading_eq_bot`), so
  its cohomology vanishes there (`TauCeti.DGRightModuleCat.cohomologyGrading_truncGE_eq_bot`);
* when the cohomology of `M` vanishes below `m` the projection is a quasi-isomorphism
  (`TauCeti.DGRightModuleCat.isQuasiIso_πTruncGE`).

So a DG module whose cohomology vanishes below `m`, that is, whose homology is bounded above, is
quasi-isomorphic to one concentrated in degrees `≥ m`, and the twisted complexes and index spectral
sequences with coefficients in the two agree up to quasi-isomorphism and isomorphism
(`TauCeti.TwistingCocycle.quasiIso_twistedCochainComplexMap`,
`TauCeti.TwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`). Condition (B) of
Barraud–Damian–Humilière–Oancea, Theorem 3.49(ii), bounds the homology of the coefficients from
above; the quotient truncation replaces such coefficients by quasi-isomorphic ones that are bounded
above at the chain level.

Keeping the elements of degree `≥ m` as a submodule instead does not give a sub-DG module in
general. The **stupid truncation**
`σ^{≥ m} M` (`TauCeti.DGRightModuleCat.stupidTruncGESubmodule`) consists of the elements whose
components vanish below degree `m`, the elements of homological degree at most `-m`. It is a
subcomplex, since the differential raises degrees
(`TauCeti.DGRightModuleCat.differential_mem_stupidTruncGESubmodule`), but acting by an element of
negative degree leaves it. For the algebra acting on itself and `m ≤ 0` it is a sub-DG module
exactly when the algebra vanishes below `m`
(`TauCeti.DGRightModuleCat.forall_op_smul_mem_stupidTruncGESubmodule_iff`), since it contains the
unit.

## Main definitions

* `TauCeti.DGRightModuleCat.truncLESubmodule`: the elements of `τ^{≤ m} M`, as a right submodule.
* `TauCeti.DGRightModuleCat.truncLE`: the canonical truncation `τ^{≤ m} M` as a DG right module.
* `TauCeti.DGRightModuleCat.ιTruncLE`: its inclusion into `M`.
* `TauCeti.DGRightModuleCat.truncLEInclusion`: the inclusion `τ^{≤ m} M ⟶ τ^{≤ m'} M` for `m ≤ m'`.
* `TauCeti.DGRightModuleCat.truncLEMap`, `TauCeti.DGRightModuleCat.truncLEFunctor`: the truncation
  of a morphism, and the truncation as a functor.
* `TauCeti.DGRightModuleCat.ιTruncLENatTrans`: the inclusions, as a natural transformation.
* `TauCeti.DGRightModuleCat.truncGEKer`: the kernel of the quotient truncation `τ^{≥ m} M`, as a
  right submodule.
* `TauCeti.DGRightModuleCat.truncGE`: the quotient truncation `τ^{≥ m} M` as a DG right module.
* `TauCeti.DGRightModuleCat.πTruncGE`: the projection of `M` onto it.
* `TauCeti.DGRightModuleCat.truncGEDesc`: the morphism `τ^{≥ m} M ⟶ N` induced by a morphism
  `M ⟶ N` killing `truncGEKer`.
* `TauCeti.DGRightModuleCat.truncGEProjection`: the projection `τ^{≥ m} M ⟶ τ^{≥ m'} M` for
  `m ≤ m'`.
* `TauCeti.DGRightModuleCat.stupidTruncGESubmodule`: the elements of the stupid truncation
  `σ^{≥ m} M`, as an `R`-submodule.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §1.2 (truncations).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary 4.17, the proof of Theorem K and
  Theorem 3.49.
-/

public section

open CategoryTheory DirectSum MulOpposite

namespace TauCeti

namespace DGRightModuleCat

universe v uR uA uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (M : DGRightModuleCat.{uR, uA, uM} h)

/-! ### The underlying submodule -/

section Carrier

/-- The elements of `M` whose components of degree above `m` vanish and whose component of degree
`m` lies in `S`, as an `R`-submodule. With `S` the cycles these are the elements of `τ^{≤ m} M`,
and with `S` the coboundaries the elements killed by `τ^{≥ m} M`. -/
private def truncCarrier (m : ℤ) (S : Submodule R M) : Submodule R M where
  carrier := {x | (∀ p, m < p → (decompose M.grading x p : M) = 0) ∧
    (decompose M.grading x m : M) ∈ S}
  add_mem' {x y} hx hy := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · simp [decompose_add, hx.1 p hp, hy.1 p hp]
    · simpa [decompose_add] using add_mem hx.2 hy.2
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  smul_mem' r x hx := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, hx.1 p hp, smul_zero]
    · rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      exact Submodule.smul_mem _ r hx.2

variable {M}

/-- A homogeneous element of degree `p` lies in `truncCarrier M m S` exactly when it vanishes if
`p > m` and lies in `S` if `p = m`. -/
private theorem mem_truncCarrier_iff_of_mem {m p : ℤ} {S : Submodule R M} {y : M}
    (hy : y ∈ M.grading p) : y ∈ truncCarrier M m S ↔ (m < p → y = 0) ∧ (p = m → y ∈ S) := by
  classical
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun hp ↦ ?_, ?_⟩
    · simpa [decompose_of_mem_same M.grading hy] using h₁ p hp
    · rintro rfl
      simpa [decompose_of_mem_same M.grading hy] using h₂
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · by_cases hqp : p = q
      · subst hqp
        simp [h₁ hq]
      · exact decompose_of_mem_ne M.grading hy hqp
    · by_cases hpm : p = m
      · subst hpm
        simpa [decompose_of_mem_same M.grading hy] using h₂ rfl
      · simp [decompose_of_mem_ne M.grading hy hpm]

/-- `truncCarrier M m S` increases with `m`. -/
private theorem truncCarrier_mono (S : Submodule R M) : Monotone (truncCarrier M · S) := by
  intro m m' hmm' x hx
  refine ⟨fun p hp ↦ hx.1 p (lt_of_le_of_lt hmm' hp), ?_⟩
  rcases lt_or_eq_of_le hmm' with hlt | rfl
  · rw [hx.1 m' hlt]
    exact zero_mem S
  · exact hx.2

/-- The homogeneous components of an element of `truncCarrier M m S` lie in it. -/
private theorem decompose_mem_truncCarrier {m : ℤ} {S : Submodule R M} {x : M}
    (hx : x ∈ truncCarrier M m S) (q : ℤ) : (decompose M.grading x q : M) ∈ truncCarrier M m S := by
  rw [mem_truncCarrier_iff_of_mem (SetLike.coe_mem _)]
  exact ⟨hx.1 q, fun hq ↦ hq ▸ hx.2⟩

/-- `truncCarrier M m S` is stable under the differential when `S` lies between the coboundaries
and the cycles. -/
private theorem differential_mem_truncCarrier {m : ℤ} {S : Submodule R M}
    (hBS : LinearMap.range M.differential ≤ S) (hSZ : S ≤ LinearMap.ker M.differential) {x : M}
    (hx : x ∈ truncCarrier M m S) : M.differential x ∈ truncCarrier M m S := by
  classical
  rw [← sum_support_decompose M.grading x, map_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  have hq := decompose_mem_truncCarrier hx q
  rw [mem_truncCarrier_iff_of_mem (SetLike.coe_mem _)] at hq
  rw [mem_truncCarrier_iff_of_mem
    (M.isDGRightModule.isHomogeneous.map_mem (SetLike.coe_mem (decompose M.grading x q)))]
  refine ⟨fun hmq ↦ ?_, fun _ ↦ hBS (LinearMap.mem_range_self _ _)⟩
  rcases lt_or_eq_of_le (Int.le_of_lt_add_one hmq) with hlt | rfl
  · rw [hq.1 hlt, map_zero]
  · exact hSZ (hq.2 rfl)

/-- `truncCarrier M m S` is stable under the right action of the algebra as soon as homogeneous
algebra elements send its homogeneous elements into it. -/
private theorem op_smul_mem_truncCarrier {m : ℤ} {S : Submodule R M}
    (hS : ∀ {e p : ℤ} {a : A} {y : M}, a ∈ 𝒜 e → y ∈ M.grading p → y ∈ truncCarrier M m S →
      op a • y ∈ truncCarrier M m S)
    (a : A) {x : M} (hx : x ∈ truncCarrier M m S) : op a • x ∈ truncCarrier M m S := by
  classical
  rw [← sum_support_decompose 𝒜 a, ← sum_support_decompose M.grading x, Finset.op_sum,
    Finset.sum_smul]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  exact hS (SetLike.coe_mem _) (SetLike.coe_mem _) (decompose_mem_truncCarrier hx q)

variable (M) in
/-- `truncCarrier M m S` as a right submodule, when it is stable under the right action of
homogeneous algebra elements on its homogeneous elements. -/
private def truncSubmodule (m : ℤ) (S : Submodule R M)
    (hS : ∀ {e p : ℤ} {a : A} {y : M}, a ∈ 𝒜 e → y ∈ M.grading p → y ∈ truncCarrier M m S →
      op a • y ∈ truncCarrier M m S) : Submodule Aᵐᵒᵖ M :=
  { (truncCarrier M m S).toAddSubmonoid with
    smul_mem' := fun a _ hx ↦ by
      have := op_smul_mem_truncCarrier hS a.unop hx
      rw [op_unop] at this
      exact this }

variable (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
include h𝒜

/-- Over a nonpositively graded algebra, an element of positive degree acts by zero. -/
private theorem op_smul_eq_zero_of_pos {e : ℤ} {a : A} (ha : a ∈ 𝒜 e) (he : 0 < e) (y : M) :
    op a • y = 0 := by
  rw [h𝒜 e he, Submodule.mem_bot] at ha
  rw [ha, op_zero, zero_smul]

/-- A homogeneous algebra element acting on a homogeneous element of `τ^{≤ m}` gives an element
of `τ^{≤ m}`. -/
private theorem op_smul_mem_truncCarrier_ker_of_mem {m e p : ℤ} {a : A} (ha : a ∈ 𝒜 e) {y : M}
    (hy : y ∈ M.grading p) (hyτ : y ∈ truncCarrier M m (LinearMap.ker M.differential)) :
    op a • y ∈ truncCarrier M m (LinearMap.ker M.differential) := by
  rcases lt_or_ge 0 e with he | he
  · rw [op_smul_eq_zero_of_pos h𝒜 ha he]
    exact zero_mem _
  rw [mem_truncCarrier_iff_of_mem hy] at hyτ
  rw [mem_truncCarrier_iff_of_mem (op_smul_mem_of_mem_graded ha hy)]
  rcases lt_trichotomy p m with hpm | rfl | hpm
  · exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · rcases lt_or_eq_of_le he with he | rfl
    · exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    · refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩
      rw [LinearMap.mem_ker, M.isDGRightModule.leibniz_of_map_eq_zero y
        (h.map_eq_zero_of_mem_of_eq_bot ha (h𝒜 _ one_pos)), LinearMap.mem_ker.1 (hyτ.2 rfl),
        smul_zero]
  · rw [hyτ.1 hpm, smul_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ zero_mem _⟩

end Carrier

/-- The elements of the canonical truncation `τ^{≤ m} M` of a DG right module over a
nonpositively graded DG algebra, as a right submodule: those whose components of degree above `m`
vanish and whose component of degree `m` is a cycle. -/
def truncLESubmodule (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (m : ℤ) : Submodule Aᵐᵒᵖ M :=
  truncSubmodule M m (LinearMap.ker M.differential) fun ha hy hyτ ↦
    op_smul_mem_truncCarrier_ker_of_mem h𝒜 ha hy hyτ

variable {M} {h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥}

/-- Membership in `τ^{≤ m} M`: the components of degree above `m` vanish and the component of
degree `m` is a cycle. -/
theorem mem_truncLESubmodule {m : ℤ} {x : M} :
    x ∈ M.truncLESubmodule h𝒜 m ↔ (∀ p, m < p → (decompose M.grading x p : M) = 0) ∧
      M.differential (decompose M.grading x m : M) = 0 :=
  Iff.rfl

/-- A homogeneous element of degree `p` lies in `τ^{≤ m} M` exactly when it vanishes if `m < p`
and is a cycle if `p = m`. -/
theorem mem_truncLESubmodule_iff_of_mem {m p : ℤ} {y : M} (hy : y ∈ M.grading p) :
    y ∈ M.truncLESubmodule h𝒜 m ↔ (m < p → y = 0) ∧ (p = m → M.differential y = 0) :=
  mem_truncCarrier_iff_of_mem hy

/-- Every homogeneous element of degree `p < m` lies in `τ^{≤ m} M`. -/
theorem mem_truncLESubmodule_of_lt {m p : ℤ} {y : M} (hy : y ∈ M.grading p) (hpm : p < m) :
    y ∈ M.truncLESubmodule h𝒜 m :=
  (mem_truncLESubmodule_iff_of_mem hy).2
    ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩

/-- Every cycle of degree `m` lies in `τ^{≤ m} M`. -/
theorem mem_truncLESubmodule_of_differential_eq_zero {m : ℤ} {y : M} (hy : y ∈ M.grading m)
    (hdy : M.differential y = 0) : y ∈ M.truncLESubmodule h𝒜 m :=
  (mem_truncLESubmodule_iff_of_mem hy).2 ⟨fun h ↦ absurd h (lt_irrefl m), fun _ ↦ hdy⟩

variable (M h𝒜) in
/-- `τ^{≤ m} M` is homogeneous: the homogeneous components of its elements lie in it. -/
theorem isHomogeneous_truncLESubmodule (m : ℤ) :
    (M.truncLESubmodule h𝒜 m).IsHomogeneous M.grading :=
  fun q _ hx ↦ decompose_mem_truncCarrier hx q

/-- The differential of an element of `τ^{≤ m} M` lies in `τ^{≤ m} M`. -/
theorem differential_mem_truncLESubmodule {m : ℤ} {x : M} (hx : x ∈ M.truncLESubmodule h𝒜 m) :
    M.differential x ∈ M.truncLESubmodule h𝒜 m :=
  differential_mem_truncCarrier M.isDGRightModule.range_le_ker le_rfl hx

/-- The truncations increase with the truncation degree. -/
theorem truncLESubmodule_mono : Monotone (M.truncLESubmodule h𝒜) :=
  fun _ _ hmm' _ hx ↦ truncCarrier_mono _ hmm' hx

/-- Every element of `M` lies in some truncation `τ^{≤ m} M`. -/
theorem exists_mem_truncLESubmodule (x : M) : ∃ m, x ∈ M.truncLESubmodule h𝒜 m := by
  classical
  obtain ⟨b, hb⟩ := (decompose M.grading x).support.bddAbove
  have hzero : ∀ p, b < p → (decompose M.grading x p : M) = 0 := fun p hp ↦ by
    have hp' : p ∉ (decompose M.grading x).support := fun hmem ↦ absurd (hb hmem) (not_le.2 hp)
    rw [DFinsupp.notMem_support_iff.1 hp', ZeroMemClass.coe_zero]
  exact ⟨b + 1, mem_truncLESubmodule.2
    ⟨fun p hp ↦ hzero p (by omega), by rw [hzero (b + 1) (by omega), map_zero]⟩⟩

/-- Every finite set of elements of `M` lies in one truncation `τ^{≤ m} M`: the truncations form a
directed family exhausting `M`. -/
theorem exists_forall_mem_truncLESubmodule (s : Finset M) :
    ∃ m, ∀ x ∈ s, x ∈ M.truncLESubmodule h𝒜 m := by
  classical
  choose k hk using fun x : M ↦ exists_mem_truncLESubmodule (h𝒜 := h𝒜) x
  obtain ⟨b, hb⟩ := (s.image k).bddAbove
  exact ⟨b, fun x hx ↦ truncLESubmodule_mono (hb (Finset.mem_image_of_mem k hx)) (hk x)⟩

/-- **The truncations exhaust the module.** -/
theorem iSup_truncLESubmodule : ⨆ m, M.truncLESubmodule h𝒜 m = ⊤ :=
  eq_top_iff.2 fun x _ ↦ by
    obtain ⟨m, hm⟩ := exists_mem_truncLESubmodule (h𝒜 := h𝒜) x
    exact Submodule.mem_iSup_of_mem m hm

/-! ### The truncation as a DG right module -/

variable (M h𝒜)

/-- The grading of `τ^{≤ m} M`, inherited from `M`. -/
private def truncLEGrading (m : ℤ) (p : ℤ) : Submodule R (M.truncLESubmodule h𝒜 m) :=
  (M.grading p).comap ((M.truncLESubmodule h𝒜 m).subtype.restrictScalars R)

/-- The differential of `τ^{≤ m} M`, the restriction of the differential of `M`. -/
private def truncLEDifferential (m : ℤ) :
    M.truncLESubmodule h𝒜 m →ₗ[R] M.truncLESubmodule h𝒜 m :=
  (M.differential.comp ((M.truncLESubmodule h𝒜 m).subtype.restrictScalars R)).codRestrict
    ((M.truncLESubmodule h𝒜 m).restrictScalars R) fun x ↦
      differential_mem_truncLESubmodule x.property

private noncomputable instance (m : ℤ) : Decomposition (truncLEGrading M h𝒜 m) :=
  TauCeti.DirectSum.Decomposition.restrict M.grading (truncLEGrading M h𝒜 m)
    ((M.truncLESubmodule h𝒜 m).subtype.restrictScalars R) Subtype.val_injective
    (fun _ _ ↦ Iff.rfl) fun p x ↦
      ⟨⟨(decompose M.grading (x : M) p : M),
        M.isHomogeneous_truncLESubmodule h𝒜 m p x.property⟩, rfl⟩

private instance (m : ℤ) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (truncLEGrading M h𝒜 m) where
  smul_mem {_ _ _ _} ha hx := M.gradedSMul.smul_mem ha hx

/-- **The canonical truncation** `τ^{≤ m} M` of a DG right module over a nonpositively graded DG
algebra: the sub-DG module which is `M^p` in degrees `p < m`, the cycles of `M` in degree `m`, and
`0` above. Its elements are those of `truncLESubmodule` through `truncLEEquiv`. -/
noncomputable def truncLE (m : ℤ) : DGRightModuleCat.{uR, uA, uM} h where
  carrier := M.truncLESubmodule h𝒜 m
  grading := truncLEGrading M h𝒜 m
  differential := truncLEDifferential M h𝒜 m
  isDGRightModule :=
    { isHomogeneous := LinearMap.isHomogeneous_def.2 fun _ _ hx ↦
        M.isDGRightModule.isHomogeneous.map_mem hx
      sq_zero := fun x ↦ Subtype.ext (M.isDGRightModule.sq_zero x)
      leibniz := fun hx a ↦ Subtype.ext (M.isDGRightModule.leibniz hx a) }

/-- The elements of `τ^{≤ m} M` are the elements of `truncLESubmodule`. Consumers use this
equivalence rather than unfolding `truncLE`. -/
noncomputable def truncLEEquiv (m : ℤ) : M.truncLE h𝒜 m ≃ₗ[Aᵐᵒᵖ] M.truncLESubmodule h𝒜 m :=
  LinearEquiv.refl Aᵐᵒᵖ (M.truncLESubmodule h𝒜 m)

variable {M h𝒜}

/-- An element of `τ^{≤ m} M` has degree `p` exactly when it has degree `p` in `M`. -/
@[simp]
theorem mem_truncLE_grading {m p : ℤ} {x : M.truncLE h𝒜 m} :
    x ∈ (M.truncLE h𝒜 m).grading p ↔ (M.truncLEEquiv h𝒜 m x : M) ∈ M.grading p :=
  Iff.rfl

/-- The differential of `τ^{≤ m} M` is the differential of `M`. -/
@[simp]
theorem coe_truncLEEquiv_differential {m : ℤ} (x : M.truncLE h𝒜 m) :
    (M.truncLEEquiv h𝒜 m ((M.truncLE h𝒜 m).differential x) : M) =
      M.differential (M.truncLEEquiv h𝒜 m x) :=
  (rfl)

variable (M h𝒜)

/-- The inclusion `τ^{≤ m} M ⟶ M` of the canonical truncation. -/
noncomputable def ιTruncLE (m : ℤ) : M.truncLE h𝒜 m ⟶ M where
  toLinearMap := (M.truncLESubmodule h𝒜 m).subtype ∘ₗ (M.truncLEEquiv h𝒜 m).toLinearMap
  map_mem' hx := hx
  map_d' _ := (rfl)

variable {M h𝒜}

/-- The inclusion of the truncation sends an element to itself. -/
@[simp]
theorem ιTruncLE_apply {m : ℤ} (x : M.truncLE h𝒜 m) :
    M.ιTruncLE h𝒜 m x = (M.truncLEEquiv h𝒜 m x : M) :=
  (rfl)

/-- The inclusion of the truncation is injective. -/
theorem ιTruncLE_injective (m : ℤ) : Function.Injective (M.ιTruncLE h𝒜 m) :=
  Subtype.val_injective.comp (M.truncLEEquiv h𝒜 m).injective

/-- The image of the inclusion of `τ^{≤ m} M` is `truncLESubmodule`. -/
@[simp]
theorem range_ιTruncLE (m : ℤ) :
    Set.range (M.ιTruncLE h𝒜 m) = M.truncLESubmodule h𝒜 m := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(M.truncLEEquiv h𝒜 m).symm ⟨x, hx⟩, by simp⟩⟩
  rintro ⟨y, rfl⟩
  exact (M.truncLEEquiv h𝒜 m y).property

/-- Every finite set of elements of `M` lies in the image of one inclusion `τ^{≤ m} M ⟶ M`: the
inclusions of the truncations form a directed family exhausting `M`. -/
theorem exists_forall_mem_range_ιTruncLE (s : Finset M) :
    ∃ m, ∀ x ∈ s, x ∈ Set.range (M.ιTruncLE h𝒜 m) :=
  (M.exists_forall_mem_truncLESubmodule (h𝒜 := h𝒜) s).imp fun _ hk x hx ↦ by
    rw [range_ιTruncLE]
    exact hk x hx

variable (M h𝒜) in
/-- The inclusion `τ^{≤ m} M ⟶ τ^{≤ m'} M` of truncations for `m ≤ m'`. -/
noncomputable def truncLEInclusion {m m' : ℤ} (hmm' : m ≤ m') :
    M.truncLE h𝒜 m ⟶ M.truncLE h𝒜 m' where
  toLinearMap := (M.truncLEEquiv h𝒜 m').symm.toLinearMap ∘ₗ
    Submodule.inclusion (truncLESubmodule_mono hmm') ∘ₗ (M.truncLEEquiv h𝒜 m).toLinearMap
  map_mem' hx := hx
  map_d' _ := (rfl)

/-- The inclusion of truncations sends an element to itself. -/
@[simp]
theorem coe_truncLEEquiv_truncLEInclusion {m m' : ℤ} (hmm' : m ≤ m') (x : M.truncLE h𝒜 m) :
    (M.truncLEEquiv h𝒜 m' (M.truncLEInclusion h𝒜 hmm' x) : M) = M.truncLEEquiv h𝒜 m x :=
  (rfl)

/-- The inclusions of truncations are compatible with the inclusions into `M`. -/
@[reassoc (attr := simp)]
theorem truncLEInclusion_ιTruncLE {m m' : ℤ} (hmm' : m ≤ m') :
    M.truncLEInclusion h𝒜 hmm' ≫ M.ιTruncLE h𝒜 m' = M.ιTruncLE h𝒜 m :=
  hom_ext fun _ ↦ by rw [comp_apply]; rfl

/-- The inclusion of a truncation into itself is the identity. -/
@[simp]
theorem truncLEInclusion_refl (m : ℤ) :
    M.truncLEInclusion h𝒜 (le_refl m) = 𝟙 (M.truncLE h𝒜 m) :=
  hom_ext fun _ ↦ by rw [id_apply]; rfl

/-- The inclusions of truncations compose. -/
@[reassoc (attr := simp)]
theorem truncLEInclusion_comp_truncLEInclusion {m m' m'' : ℤ} (hmm' : m ≤ m')
    (hm'm'' : m' ≤ m'') :
    M.truncLEInclusion h𝒜 hmm' ≫ M.truncLEInclusion h𝒜 hm'm'' =
      M.truncLEInclusion h𝒜 (hmm'.trans hm'm'') :=
  hom_ext fun _ ↦ by rw [comp_apply]; rfl

/-- **The truncation `τ^{≤ m} M` vanishes above the truncation degree.** -/
theorem truncLE_grading_eq_bot {m p : ℤ} (hp : m < p) : (M.truncLE h𝒜 m).grading p = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot R).2 ?_
  rw [mem_truncLE_grading] at hx
  have hx0 := ((mem_truncLESubmodule_iff_of_mem hx).1 (M.truncLEEquiv h𝒜 m x).property).1 hp
  exact (M.truncLEEquiv h𝒜 m).injective (Subtype.ext (by simpa using hx0))

/-- The terms of the underlying complex of `τ^{≤ m} M` above the truncation degree are zero. -/
theorem subsingleton_truncLE_toCochainComplex_X {m p : ℤ} (hp : m < p) :
    Subsingleton ((M.truncLE h𝒜 m).toCochainComplex.X p) :=
  subsingleton_gradedCochainComplex_X (truncLE_grading_eq_bot hp)

/-! ### Cohomology of the truncation -/

/-- **The truncation is injective on cohomology.** A cycle of `τ^{≤ m} M` that bounds in `M`
already bounds in `τ^{≤ m} M`: keep the components of degree below `m` of a primitive. -/
theorem injective_cohomologyMap_ιTruncLE (m : ℤ) :
    Function.Injective (DGRightModuleHom.cohomologyMap (M.ιTruncLE h𝒜 m)) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [DGRightModuleHom.cohomologyMap_mk, IsDGRightModule.quotientMk_eq_zero_iff,
    IsDGRightModule.mem_boundaries, DGRightModuleHom.cyclesMap_apply_coe] at hc
  obtain ⟨y, hy⟩ := hc
  rw [IsDGRightModule.quotientMk_eq_zero_iff, IsDGRightModule.mem_boundaries]
  -- The part of `y` of degree below `m` is a primitive of `z` inside the truncation.
  let y' : M := ∑ q ∈ (decompose M.grading y).support with q < m, (decompose M.grading y q : M)
  have hy'τ : y' ∈ M.truncLESubmodule h𝒜 m :=
    Submodule.sum_mem _ fun q hq ↦
      mem_truncLESubmodule_of_lt (SetLike.coe_mem _) (Finset.mem_filter.1 hq).2
  refine ⟨(M.truncLEEquiv h𝒜 m).symm ⟨y', hy'τ⟩, (M.truncLEEquiv h𝒜 m).injective ?_⟩
  refine Subtype.ext ?_
  have hzτ := (M.truncLEEquiv h𝒜 m (z : M.truncLE h𝒜 m)).property
  rw [ιTruncLE_apply] at hy
  -- The components of `y` of degree `q ≥ m` are cycles, since `d (y_q) = z_{q + 1} = 0`.
  have hcyc : ∀ q, ¬q < m → M.differential (decompose M.grading y q : M) = 0 := fun q hq ↦ by
    rw [M.isDGRightModule.map_decompose, hy]
    exact (mem_truncLESubmodule.1 hzτ).1 (q + 1) (by omega)
  rw [coe_truncLEEquiv_differential, LinearEquiv.apply_symm_apply, ← hy]
  conv_rhs => rw [← sum_support_decompose M.grading y, map_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (· < m)]
  rw [Finset.sum_eq_zero fun q hq ↦ hcyc q (Finset.mem_filter.1 hq).2, add_zero, map_sum]

/-- **In degrees `p ≤ m` the truncation is surjective on cohomology.** Every class of degree
`p ≤ m` of `M` is the image of a class of degree `p` of `τ^{≤ m} M`: its representing cycles lie
in the truncation. Together with `injective_cohomologyMap_ιTruncLE` this gives
`H^p(τ^{≤ m} M) ≅ H^p(M)` for `p ≤ m`. -/
theorem exists_cohomologyMap_ιTruncLE_eq {m p : ℤ} (hp : p ≤ m)
    {x : M.isDGRightModule.Cohomology} (hx : x ∈ M.isDGRightModule.cohomologyGrading p) :
    ∃ y ∈ (M.truncLE h𝒜 m).isDGRightModule.cohomologyGrading p,
      DGRightModuleHom.cohomologyMap (M.ιTruncLE h𝒜 m) y = x := by
  obtain ⟨z, hz, rfl⟩ := M.isDGRightModule.mem_cohomologyGrading.1 hx
  have hdz : M.differential z = 0 := M.isDGRightModule.mem_cycles.1 z.property
  have hzτ : (z : M) ∈ M.truncLESubmodule h𝒜 m := by
    rcases lt_or_eq_of_le hp with hlt | rfl
    · exact mem_truncLESubmodule_of_lt hz hlt
    · exact mem_truncLESubmodule_of_differential_eq_zero hz hdz
  have hw : (M.truncLE h𝒜 m).differential ((M.truncLEEquiv h𝒜 m).symm ⟨z, hzτ⟩) = 0 :=
    (M.truncLEEquiv h𝒜 m).injective <| Subtype.ext <| by
      rw [coe_truncLEEquiv_differential, LinearEquiv.apply_symm_apply, map_zero]
      exact hdz
  let w : (M.truncLE h𝒜 m).isDGRightModule.cycles :=
    ⟨(M.truncLEEquiv h𝒜 m).symm ⟨z, hzτ⟩, (M.truncLE h𝒜 m).isDGRightModule.mem_cycles.2 hw⟩
  refine ⟨Submodule.Quotient.mk w, IsDGRightModule.quotientMk_mem_cohomologyGrading _ ?_, ?_⟩
  · rw [mem_truncLE_grading, LinearEquiv.apply_symm_apply]
    exact hz
  · rw [DGRightModuleHom.cohomologyMap_mk]
    congr 1
    exact Subtype.ext (by rw [DGRightModuleHom.cyclesMap_apply_coe, ιTruncLE_apply,
      LinearEquiv.apply_symm_apply])

/-- **The cohomology of the truncation vanishes above the truncation degree.** -/
theorem cohomologyGrading_truncLE_eq_bot {m p : ℤ} (hp : m < p) :
    (M.truncLE h𝒜 m).isDGRightModule.cohomologyGrading p = ⊥ :=
  (M.truncLE h𝒜 m).isDGRightModule.cohomologyGrading_eq_bot_of_grading_eq_bot
    (truncLE_grading_eq_bot hp)

/-- **The truncation is a quasi-isomorphism when the cohomology of `M` vanishes above the
truncation degree.** -/
theorem isQuasiIso_ιTruncLE {m : ℤ}
    (hM : ∀ p, m < p → M.isDGRightModule.cohomologyGrading p = ⊥) :
    IsQuasiIso (M.ιTruncLE h𝒜 m) := by
  classical
  refine (DGRightModuleHom.isQuasiIso_iff _).2 ⟨injective_cohomologyMap_ιTruncLE m, fun x ↦ ?_⟩
  have hx : x ∈ LinearMap.range (DGRightModuleHom.cohomologyMap (M.ιTruncLE h𝒜 m)) := by
    rw [← sum_support_decompose M.isDGRightModule.cohomologyGrading x]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rcases le_or_gt p m with hpm | hpm
    · obtain ⟨y, -, hy⟩ := exists_cohomologyMap_ιTruncLE_eq (h𝒜 := h𝒜) hpm
        (SetLike.coe_mem (decompose M.isDGRightModule.cohomologyGrading x p))
      exact ⟨y, hy⟩
    · have h0 : (decompose M.isDGRightModule.cohomologyGrading x p :
          M.isDGRightModule.Cohomology) = 0 :=
        (Submodule.mem_bot R).1 ((hM p hpm).le (SetLike.coe_mem _))
      rw [h0]
      exact zero_mem _
  exact LinearMap.mem_range.1 hx

/-! ### Functoriality of the truncation -/

section Functoriality

variable {N P : DGRightModuleCat.{uR, uA, uM} h}

/-- A morphism of DG right modules carries `τ^{≤ m} M` into `τ^{≤ m} N`. -/
theorem map_mem_truncLESubmodule (f : M ⟶ N) {m : ℤ} {x : M}
    (hx : x ∈ M.truncLESubmodule h𝒜 m) : f x ∈ N.truncLESubmodule h𝒜 m := by
  rw [mem_truncLESubmodule] at hx ⊢
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [← map_decompose, hx.1 p hp, map_zero]
  · rw [← map_decompose, map_d, hx.2, map_zero]

variable (h𝒜) in
/-- **The truncation of a morphism** `τ^{≤ m} f : τ^{≤ m} M ⟶ τ^{≤ m} N`, the restriction of a
morphism of DG right modules to the canonical truncations. -/
noncomputable def truncLEMap (f : M ⟶ N) (m : ℤ) : M.truncLE h𝒜 m ⟶ N.truncLE h𝒜 m where
  toLinearMap := (N.truncLEEquiv h𝒜 m).symm.toLinearMap ∘ₗ
    f.toLinearMap.restrict (fun _ hx ↦ map_mem_truncLESubmodule f hx) ∘ₗ
      (M.truncLEEquiv h𝒜 m).toLinearMap
  map_mem' hx := GradedFunLike.map_mem f hx
  map_d' _ := Subtype.ext (map_d f _)

/-- The truncation of a morphism acts as the morphism. -/
@[simp]
theorem coe_truncLEEquiv_truncLEMap (f : M ⟶ N) (m : ℤ) (x : M.truncLE h𝒜 m) :
    (N.truncLEEquiv h𝒜 m (truncLEMap h𝒜 f m x) : N) = f (M.truncLEEquiv h𝒜 m x) :=
  (rfl)

/-- The truncation of a morphism is compatible with the inclusions of the truncations. -/
@[reassoc (attr := simp)]
theorem truncLEMap_ιTruncLE (f : M ⟶ N) (m : ℤ) :
    truncLEMap h𝒜 f m ≫ N.ιTruncLE h𝒜 m = M.ιTruncLE h𝒜 m ≫ f :=
  hom_ext fun _ ↦ by rw [comp_apply, comp_apply]; rfl

/-- The truncation of the identity is the identity. -/
@[simp]
theorem truncLEMap_id (m : ℤ) : truncLEMap h𝒜 (𝟙 M) m = 𝟙 (M.truncLE h𝒜 m) :=
  hom_ext fun _ ↦ (M.truncLEEquiv h𝒜 m).injective <| Subtype.ext <| by
    rw [coe_truncLEEquiv_truncLEMap, id_apply, id_apply]

/-- The truncation of a composite is the composite of the truncations. -/
@[simp]
theorem truncLEMap_comp (f : M ⟶ N) (g : N ⟶ P) (m : ℤ) :
    truncLEMap h𝒜 (f ≫ g) m = truncLEMap h𝒜 f m ≫ truncLEMap h𝒜 g m :=
  hom_ext fun _ ↦ (P.truncLEEquiv h𝒜 m).injective <| Subtype.ext <| by
    rw [comp_apply, coe_truncLEEquiv_truncLEMap, coe_truncLEEquiv_truncLEMap,
      coe_truncLEEquiv_truncLEMap, comp_apply]

/-- **The truncation preserves quasi-isomorphisms**: `H^p(τ^{≤ m} M)` is `H^p(M)` for `p ≤ m`
and `0` above. -/
theorem isQuasiIso_truncLEMap {f : M ⟶ N} (hf : IsQuasiIso f) (m : ℤ) :
    IsQuasiIso (truncLEMap h𝒜 f m) := by
  classical
  have hcomm (y : (M.truncLE h𝒜 m).isDGRightModule.Cohomology) :
      DGRightModuleHom.cohomologyMap (N.ιTruncLE h𝒜 m)
          (DGRightModuleHom.cohomologyMap (truncLEMap h𝒜 f m) y) =
        DGRightModuleHom.cohomologyMap f
          (DGRightModuleHom.cohomologyMap (M.ιTruncLE h𝒜 m) y) :=
    LinearMap.congr_fun ((DGRightModuleHom.cohomologyMap_comp _ _).symm.trans
      ((congrArg DGRightModuleHom.cohomologyMap (truncLEMap_ιTruncLE f m)).trans
        (DGRightModuleHom.cohomologyMap_comp _ _))) y
  have hfb := (DGRightModuleHom.isQuasiIso_iff f).1 hf
  refine (DGRightModuleHom.isQuasiIso_iff _).2 ⟨fun y y' hyy' ↦ ?_, fun z ↦ ?_⟩
  · have := congrArg (DGRightModuleHom.cohomologyMap (N.ιTruncLE h𝒜 m)) hyy'
    rw [hcomm, hcomm] at this
    exact injective_cohomologyMap_ιTruncLE m (hfb.1 this)
  -- Every component of `z` has a preimage: in degrees `p ≤ m` through `H^p(τ^{≤ m}) ≅ H^p` on
  -- both sides, and above `m` it vanishes.
  have hz : z ∈ LinearMap.range (DGRightModuleHom.cohomologyMap (truncLEMap h𝒜 f m)) := by
    rw [← sum_support_decompose (N.truncLE h𝒜 m).isDGRightModule.cohomologyGrading z]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rcases le_or_gt p m with hpm | hpm
    · obtain ⟨v, hv, hfv⟩ :=
        DGRightModuleHom.IsQuasiIso.exists_mem_cohomologyGrading_cohomologyMap_eq hf
          (DGRightModuleHom.cohomologyMap_mem_cohomologyGrading (N.ιTruncLE h𝒜 m)
          (SetLike.coe_mem (decompose (N.truncLE h𝒜 m).isDGRightModule.cohomologyGrading z p)))
      obtain ⟨y, -, hy⟩ := exists_cohomologyMap_ιTruncLE_eq (h𝒜 := h𝒜) hpm hv
      refine ⟨y, injective_cohomologyMap_ιTruncLE m ?_⟩
      rw [hcomm, hy, hfv]
    · rw [(Submodule.mem_bot R).1 ((cohomologyGrading_truncLE_eq_bot (M := N) (h𝒜 := h𝒜)
        hpm).le (SetLike.coe_mem _))]
      exact zero_mem _
  exact LinearMap.mem_range.1 hz

variable (h h𝒜) in
/-- **The canonical truncation `τ^{≤ m}` as a functor** on DG right modules over a nonpositively
graded DG algebra. -/
-- Exposed so that the values of the functor are the truncations by definition downstream.
@[expose] noncomputable def truncLEFunctor (m : ℤ) :
    DGRightModuleCat.{uR, uA, uM} h ⥤ DGRightModuleCat.{uR, uA, uM} h where
  obj M := M.truncLE h𝒜 m
  map f := truncLEMap h𝒜 f m
  map_id _ := truncLEMap_id m
  map_comp f g := truncLEMap_comp f g m

@[simp]
theorem truncLEFunctor_obj (m : ℤ) : (truncLEFunctor h h𝒜 m).obj M = M.truncLE h𝒜 m :=
  (rfl)

@[simp]
theorem truncLEFunctor_map (f : M ⟶ N) (m : ℤ) :
    (truncLEFunctor h h𝒜 m).map f = truncLEMap h𝒜 f m :=
  (rfl)

variable (h h𝒜) in
/-- The inclusions `τ^{≤ m} M ⟶ M` of the canonical truncations, natural in `M`. -/
-- Exposed so that the components are the inclusions by definition downstream.
@[expose] noncomputable def ιTruncLENatTrans (m : ℤ) : truncLEFunctor h h𝒜 m ⟶ 𝟭 _ where
  app M := M.ιTruncLE h𝒜 m
  naturality _ _ f := truncLEMap_ιTruncLE f m

@[simp]
theorem ιTruncLENatTrans_app (m : ℤ) : (ιTruncLENatTrans h h𝒜 m).app M = M.ιTruncLE h𝒜 m :=
  (rfl)

end Functoriality

/-- **A module concentrated in degrees `≤ m` is its own truncation**: the inclusion of
`τ^{≤ m} M` is an isomorphism. Every component of degree `m` is a cycle, as the differential lands
in degree `m + 1`, where `M` vanishes. -/
theorem isIso_ιTruncLE_of_grading_eq_bot {m : ℤ} (hm : ∀ p, m < p → M.grading p = ⊥) :
    IsIso (M.ιTruncLE h𝒜 m) := by
  have hzero (x : M) {p : ℤ} (hp : m < p) : (decompose M.grading x p : M) = 0 :=
    (Submodule.mem_bot R).1 ((hm p hp).le (SetLike.coe_mem (decompose M.grading x p)))
  have hmem (x : M) : x ∈ M.truncLESubmodule h𝒜 m :=
    mem_truncLESubmodule.2 ⟨fun p hp ↦ hzero x hp, by
      rw [M.isDGRightModule.map_decompose, hzero _ (lt_add_one m)]⟩
  let σ : M ⟶ M.truncLE h𝒜 m :=
    { toLinearMap := (M.truncLEEquiv h𝒜 m).symm.toLinearMap ∘ₗ
        LinearMap.codRestrict _ LinearMap.id hmem
      map_mem' := fun hx ↦ hx
      map_d' := fun _ ↦ (rfl) }
  have hσ (x : M) : (M.truncLEEquiv h𝒜 m (σ x) : M) = x := (rfl)
  refine ⟨σ, hom_ext fun y ↦ (M.truncLEEquiv h𝒜 m).injective (Subtype.ext ?_),
    hom_ext fun x ↦ ?_⟩
  · rw [comp_apply, hσ, ιTruncLE_apply, id_apply]
  · rw [comp_apply, ιTruncLE_apply, hσ, id_apply]

/-! ### Truncations of modules with zero differential -/

/-- The truncation `τ^{≤ m} M` of a module `M` with zero differential has zero differential. -/
theorem truncLE_differential_eq_zero (hM : M.differential = 0) (m : ℤ) :
    (M.truncLE h𝒜 m).differential = 0 :=
  LinearMap.ext fun x ↦ (M.truncLEEquiv h𝒜 m).injective <| Subtype.ext <| by
    rw [coe_truncLEEquiv_differential, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]
    exact LinearMap.congr_fun hM _

/-- **For a module `M` with zero differential, the inclusion of `τ^{≤ m} M` is bijective in degrees
`p ≤ m`**: every element of degree `p ≤ m` is a cycle, so it lies in the truncation. -/
theorem bijective_toCochainMap_ιTruncLE_f (hM : M.differential = 0) {m p : ℤ} (hp : p ≤ m) :
    Function.Bijective ((toCochainMap (M.ιTruncLE h𝒜 m)).f p).hom := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine (gradedCochainComplexXEquiv p).injective (Subtype.ext (M.ιTruncLE_injective m ?_))
    rw [← toCochainMap_f_apply, ← toCochainMap_f_apply, hxy]
  · have hy := (gradedCochainComplexXEquiv p y).property
    have hτ := (mem_truncLESubmodule_iff_of_mem (h𝒜 := h𝒜) (m := m) hy).2
      ⟨fun h ↦ absurd hp (not_le.2 h), fun _ ↦ LinearMap.congr_fun hM _⟩
    refine ⟨(gradedCochainComplexXEquiv p).symm ⟨(M.truncLEEquiv h𝒜 m).symm ⟨_, hτ⟩, ?_⟩, ?_⟩
    · rw [mem_truncLE_grading, LinearEquiv.apply_symm_apply]
      exact hy
    · refine (gradedCochainComplexXEquiv p).injective (Subtype.ext ?_)
      rw [toCochainMap_f_apply, LinearEquiv.apply_symm_apply, ιTruncLE_apply,
        LinearEquiv.apply_symm_apply]

/-! ### Functors determined by the truncations -/

/-- **Natural transformations which are isomorphisms on modules with cohomology bounded above are
isomorphisms.** Let `α : F ⟶ G` be a natural transformation between functors from DG right modules
over a nonpositively graded DG algebra to modules, which is an isomorphism on every DG right module
whose cohomology vanishes above some degree. Let `M` be a DG right module such that every element of
`F M` and of `G M` comes from some truncation `τ^{≤ k} M`, and every element of `G (τ^{≤ k} M)`
vanishing in `G M` already vanishes in some `G (τ^{≤ k'} M)`. Then `α` is an isomorphism on `M`.

The two conditions on `G` say that `G M` is the directed colimit of the `G (τ^{≤ k} M)`, the first
condition on `F` that `F M` is a quotient of it. They hold for homology of twisted complexes and
its direct limits along continuation maps, since the truncations exhaust `M`. This is how a
comparison proved for coefficients with homology bounded below, through convergent spectral
sequences, extends to arbitrary coefficients. -/
theorem isIso_app_of_forall_cohomologyGrading_eq_bot {R' : Type*} [Ring R']
    {F G : DGRightModuleCat.{uR, uA, uM} h ⥤ ModuleCat.{v} R'} (α : F ⟶ G)
    (hα : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) → IsIso (α.app N))
    (hF : ∀ x : F.obj M, ∃ k, ∃ y, F.map (M.ιTruncLE h𝒜 k) y = x)
    (hG : ∀ x : G.obj M, ∃ k, ∃ y, G.map (M.ιTruncLE h𝒜 k) y = x)
    (hG₀ : ∀ k (y : G.obj (M.truncLE h𝒜 k)), G.map (M.ιTruncLE h𝒜 k) y = 0 →
      ∃ k', ∃ hkk' : k ≤ k', G.map (M.truncLEInclusion h𝒜 hkk') y = 0) :
    IsIso (α.app M) := by
  have hτ (k : ℤ) : Function.Bijective (α.app (M.truncLE h𝒜 k)) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (hα _ ⟨k, fun _ hp ↦ M.cohomologyGrading_truncLE_eq_bot hp⟩)
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (α.app M).hom).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · -- `x` comes from `τ^{≤ k} M`, and its image under `α` vanishes in some `τ^{≤ k'} M`.
    obtain ⟨k, y, rfl⟩ := hF x
    obtain ⟨k', hkk', hk'⟩ := hG₀ k _ ((NatTrans.naturality_apply α _ y).symm.trans hx)
    have hy : F.map (M.truncLEInclusion h𝒜 hkk') y = 0 :=
      (injective_iff_map_eq_zero (α.app _).hom).1 (hτ k').1 _
        ((NatTrans.naturality_apply α _ y).trans hk')
    rw [← M.truncLEInclusion_ιTruncLE hkk', F.map_comp, ConcreteCategory.comp_apply, hy,
      map_zero]
  · obtain ⟨k, w, rfl⟩ := hG z
    obtain ⟨y, rfl⟩ := (hτ k).2 w
    exact ⟨F.map (M.ιTruncLE h𝒜 k) y, NatTrans.naturality_apply α _ y⟩

/-! ### The quotient truncation -/

section TruncGE

/-- A homogeneous algebra element acting on a homogeneous element killed by `τ^{≥ m}` gives an
element killed by `τ^{≥ m}`. -/
private theorem op_smul_mem_truncCarrier_range_of_mem (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    {m e p : ℤ} {a : A} (ha : a ∈ 𝒜 e) {y : M} (hy : y ∈ M.grading p)
    (hyK : y ∈ truncCarrier M m (LinearMap.range M.differential)) :
    op a • y ∈ truncCarrier M m (LinearMap.range M.differential) := by
  rcases lt_or_ge 0 e with he | he
  · rw [op_smul_eq_zero_of_pos h𝒜 ha he]
    exact zero_mem _
  rw [mem_truncCarrier_iff_of_mem hy] at hyK
  rw [mem_truncCarrier_iff_of_mem (op_smul_mem_of_mem_graded ha hy)]
  rcases lt_or_ge m p with hmp | hpm
  · rw [hyK.1 hmp, smul_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ zero_mem _⟩
  refine ⟨fun h ↦ absurd h (by omega), fun hem ↦ ?_⟩
  -- Only `p = m` and `e = 0` remain: then `a` is a cycle, and `y = d z` gives `y a = d (z a)`.
  obtain rfl : e = 0 := by omega
  obtain rfl : p = m := by omega
  obtain ⟨z, -, rfl⟩ := M.isDGRightModule.exists_mem_and_map_eq_of_mem_range hy (hyK.2 rfl)
  exact ⟨op a • z, M.isDGRightModule.leibniz_of_map_eq_zero z
    (h.map_eq_zero_of_mem_of_eq_bot ha (h𝒜 _ one_pos))⟩

variable (M) in
/-- The kernel of the quotient truncation `τ^{≥ m} M` of a DG right module over a nonpositively
graded DG algebra, as a right submodule: the elements whose components of degree above `m` vanish
and whose component of degree `m` is a coboundary. It is `M^p` in degrees `p < m`, the coboundaries
`B^m(M)` in degree `m` and `0` above. -/
def truncGEKer (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (m : ℤ) : Submodule Aᵐᵒᵖ M :=
  truncSubmodule M m (LinearMap.range M.differential) fun ha hy hyK ↦
    op_smul_mem_truncCarrier_range_of_mem h𝒜 ha hy hyK

/-- Membership in the kernel of `τ^{≥ m} M`: the components of degree above `m` vanish and the
component of degree `m` is a coboundary. -/
theorem mem_truncGEKer {m : ℤ} {x : M} :
    x ∈ M.truncGEKer h𝒜 m ↔ (∀ p, m < p → (decompose M.grading x p : M) = 0) ∧
      (decompose M.grading x m : M) ∈ LinearMap.range M.differential :=
  Iff.rfl

/-- A homogeneous element of degree `p` lies in the kernel of `τ^{≥ m} M` exactly when it vanishes
if `m < p` and is a coboundary if `p = m`. -/
theorem mem_truncGEKer_iff_of_mem {m p : ℤ} {y : M} (hy : y ∈ M.grading p) :
    y ∈ M.truncGEKer h𝒜 m ↔ (m < p → y = 0) ∧ (p = m → y ∈ LinearMap.range M.differential) :=
  mem_truncCarrier_iff_of_mem hy

/-- Every homogeneous element of degree `p < m` lies in the kernel of `τ^{≥ m} M`. -/
theorem mem_truncGEKer_of_lt {m p : ℤ} {y : M} (hy : y ∈ M.grading p) (hpm : p < m) :
    y ∈ M.truncGEKer h𝒜 m :=
  (mem_truncGEKer_iff_of_mem hy).2 ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩

/-- Every coboundary of degree `m` lies in the kernel of `τ^{≥ m} M`. -/
theorem mem_truncGEKer_of_mem_range {m : ℤ} {y : M} (hy : y ∈ M.grading m)
    (hdy : y ∈ LinearMap.range M.differential) : y ∈ M.truncGEKer h𝒜 m :=
  (mem_truncGEKer_iff_of_mem hy).2 ⟨fun h ↦ absurd h (lt_irrefl m), fun _ ↦ hdy⟩

variable (M h𝒜) in
/-- The kernel of `τ^{≥ m} M` is homogeneous: the homogeneous components of its elements lie in
it. -/
theorem isHomogeneous_truncGEKer (m : ℤ) : (M.truncGEKer h𝒜 m).IsHomogeneous M.grading :=
  fun q _ hx ↦ decompose_mem_truncCarrier hx q

/-- The differential of an element of the kernel of `τ^{≥ m} M` lies in it. -/
theorem differential_mem_truncGEKer {m : ℤ} {x : M} (hx : x ∈ M.truncGEKer h𝒜 m) :
    M.differential x ∈ M.truncGEKer h𝒜 m :=
  differential_mem_truncCarrier le_rfl M.isDGRightModule.range_le_ker hx

/-- The kernels of the quotient truncations increase with the truncation degree. -/
theorem truncGEKer_mono : Monotone (M.truncGEKer h𝒜) :=
  fun _ _ hmm' _ hx ↦ truncCarrier_mono _ hmm' hx

/-- **A cycle in the kernel of `τ^{≥ m} M` is the differential of an element of the kernel**, when
the cohomology of `M` vanishes below `m`: its components of degree below `m` are cycles, hence
coboundaries of elements of degree below `m - 1`, and its component of degree `m` is a coboundary
of an element of degree `m - 1`. -/
theorem exists_mem_truncGEKer_differential_eq {m : ℤ}
    (hM : ∀ p < m, M.isDGRightModule.cohomologyGrading p = ⊥) {x : M}
    (hx : x ∈ M.truncGEKer h𝒜 m) (hdx : M.differential x = 0) :
    ∃ t ∈ M.truncGEKer h𝒜 m, M.differential t = x := by
  classical
  -- First the case of a homogeneous element.
  have key : ∀ q, ∃ t ∈ M.truncGEKer h𝒜 m, M.differential t = (decompose M.grading x q : M) := by
    intro q
    have hy := SetLike.coe_mem (decompose M.grading x q)
    have hyK := (mem_truncGEKer_iff_of_mem hy).1 (M.isHomogeneous_truncGEKer h𝒜 m q hx)
    rcases lt_trichotomy q m with hqm | rfl | hmq
    · obtain ⟨t, ht, htx⟩ := M.isDGRightModule.exists_mem_and_map_eq_of_mem_range hy
        (M.isDGRightModule.mem_range_of_cohomologyGrading_eq_bot (hM q hqm) hy
          (M.isDGRightModule.map_decompose_eq_zero hdx q))
      exact ⟨t, mem_truncGEKer_of_lt ht (by omega), htx⟩
    · obtain ⟨t, ht, htx⟩ := M.isDGRightModule.exists_mem_and_map_eq_of_mem_range hy (hyK.2 rfl)
      exact ⟨t, mem_truncGEKer_of_lt ht (by omega), htx⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, hyK.1 hmq]⟩
  choose t ht htx using key
  refine ⟨∑ q ∈ (decompose M.grading x).support, t q, Submodule.sum_mem _ fun q _ ↦ ht q, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← sum_support_decompose M.grading x]
  exact Finset.sum_congr rfl fun q _ ↦ htx q

/-! ### The quotient truncation as a DG right module -/

variable (M h𝒜)

/-- The kernel of `τ^{≥ m} M` is homogeneous for the internal grading of `M`. -/
private theorem isHomogeneous_ofDecomposition_truncGEKer (m : ℤ) :
    DirectSum.SetLike.IsHomogeneous (InternalGrading.ofDecomposition M.grading).piece
      (M.truncGEKer h𝒜 m) := fun q x hx ↦ by
  rw [InternalGrading.coe_decompose_ofDecomposition_piece_apply]
  exact M.isHomogeneous_truncGEKer h𝒜 m q hx

/-- The grading of `τ^{≥ m} M`: the image of the grading of `M` in the quotient. -/
private noncomputable def truncGEInternalGrading (m : ℤ) :
    InternalGrading R (M ⧸ M.truncGEKer h𝒜 m) ℤ :=
  (InternalGrading.ofDecomposition M.grading).quotient (M.truncGEKer h𝒜 m)
    (isHomogeneous_ofDecomposition_truncGEKer M h𝒜 m)

/-- The differential of `τ^{≥ m} M`, induced by the differential of `M`. -/
private noncomputable def truncGEDifferential (m : ℤ) :
    M ⧸ M.truncGEKer h𝒜 m →ₗ[R] M ⧸ M.truncGEKer h𝒜 m :=
  (Submodule.Quotient.restrictScalarsEquiv R (M.truncGEKer h𝒜 m)).conj
    (((M.truncGEKer h𝒜 m).restrictScalars R).mapQ ((M.truncGEKer h𝒜 m).restrictScalars R)
      M.differential fun _ hx ↦ differential_mem_truncGEKer (h𝒜 := h𝒜) hx)

private theorem truncGEDifferential_mk (m : ℤ) (x : M) :
    truncGEDifferential M h𝒜 m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.differential x) := by
  simp only [truncGEDifferential, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  exact congrArg _ (Submodule.mapQ_apply _ _ _ x)

private theorem mem_truncGEInternalGrading_piece_iff {m p : ℤ} {y : M ⧸ M.truncGEKer h𝒜 m} :
    y ∈ (truncGEInternalGrading M h𝒜 m).piece p ↔
      ∃ x ∈ M.grading p, Submodule.Quotient.mk x = y := by
  rw [truncGEInternalGrading, InternalGrading.mem_quotient_piece_iff,
    InternalGrading.ofDecomposition_piece]

private theorem mk_mem_truncGEInternalGrading_piece {m p : ℤ} {x : M} (hx : x ∈ M.grading p) :
    (Submodule.Quotient.mk x : M ⧸ M.truncGEKer h𝒜 m) ∈ (truncGEInternalGrading M h𝒜 m).piece p :=
  (mem_truncGEInternalGrading_piece_iff M h𝒜).2 ⟨x, hx, rfl⟩

private instance (m : ℤ) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (truncGEInternalGrading M h𝒜 m).piece where
  smul_mem {_ _ _ _} ha hy := by
    obtain ⟨x, hx, rfl⟩ := (mem_truncGEInternalGrading_piece_iff M h𝒜).1 hy
    rw [← Submodule.Quotient.mk_smul]
    exact mk_mem_truncGEInternalGrading_piece M h𝒜 (M.gradedSMul.smul_mem ha hx)

/-- **The quotient truncation** `τ^{≥ m} M` of a DG right module over a nonpositively graded DG
algebra: the quotient DG module which is `0` in degrees `p < m`, the cokernel `M^m / B^m(M)` of the
differential in degree `m`, and `M^p` above. Its elements are the images of the elements of `M`
under `πTruncGE`. -/
noncomputable def truncGE (m : ℤ) : DGRightModuleCat.{uR, uA, uM} h where
  carrier := M ⧸ M.truncGEKer h𝒜 m
  grading := (truncGEInternalGrading M h𝒜 m).piece
  differential := truncGEDifferential M h𝒜 m
  isDGRightModule :=
    { isHomogeneous := LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_truncGEInternalGrading_piece_iff M h𝒜).1 hy
        rw [truncGEDifferential_mk]
        exact mk_mem_truncGEInternalGrading_piece M h𝒜
          (M.isDGRightModule.isHomogeneous.map_mem hx)
      sq_zero := fun y ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [truncGEDifferential_mk, truncGEDifferential_mk, M.isDGRightModule.sq_zero,
          Submodule.Quotient.mk_zero]
      leibniz := fun hy a ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_truncGEInternalGrading_piece_iff M h𝒜).1 hy
        rw [← Submodule.Quotient.mk_smul, truncGEDifferential_mk, truncGEDifferential_mk,
          M.isDGRightModule.leibniz hx a]
        simp [Units.smul_def] }

/-- The elements of `τ^{≥ m} M` are the classes of elements of `M` modulo `truncGEKer`. Consumers
use `πTruncGE` and its lemmas rather than this equivalence or the definition of `truncGE`. -/
private noncomputable def truncGEEquiv (m : ℤ) :
    M.truncGE h𝒜 m ≃ₗ[Aᵐᵒᵖ] M ⧸ M.truncGEKer h𝒜 m :=
  LinearEquiv.refl Aᵐᵒᵖ (M ⧸ M.truncGEKer h𝒜 m)

private theorem mem_truncGE_grading_iff_truncGEEquiv {m p : ℤ} {y : M.truncGE h𝒜 m} :
    y ∈ (M.truncGE h𝒜 m).grading p ↔
      truncGEEquiv M h𝒜 m y ∈ (truncGEInternalGrading M h𝒜 m).piece p :=
  Iff.rfl

/-- The projection `M ⟶ τ^{≥ m} M` onto the quotient truncation. -/
noncomputable def πTruncGE (m : ℤ) : M ⟶ M.truncGE h𝒜 m where
  toLinearMap := (truncGEEquiv M h𝒜 m).symm.toLinearMap ∘ₗ (M.truncGEKer h𝒜 m).mkQ
  map_mem' hx := mk_mem_truncGEInternalGrading_piece M h𝒜 hx
  map_d' x := (truncGEDifferential_mk M h𝒜 m x)

variable {M h𝒜}

/-- The projection onto the quotient truncation is the quotient map. -/
private theorem truncGEEquiv_πTruncGE {m : ℤ} (x : M) :
    truncGEEquiv M h𝒜 m (M.πTruncGE h𝒜 m x) = Submodule.Quotient.mk x :=
  (rfl)

/-- The projection onto the quotient truncation is surjective. -/
theorem πTruncGE_surjective (m : ℤ) : Function.Surjective (M.πTruncGE h𝒜 m) := fun y ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (truncGEEquiv M h𝒜 m y)
  exact ⟨x, (truncGEEquiv M h𝒜 m).injective (by rw [truncGEEquiv_πTruncGE, hx])⟩

/-- **The kernel of the projection `M ⟶ τ^{≥ m} M` is `truncGEKer`.** -/
@[simp]
theorem πTruncGE_eq_zero_iff {m : ℤ} {x : M} :
    M.πTruncGE h𝒜 m x = 0 ↔ x ∈ M.truncGEKer h𝒜 m := by
  rw [← (truncGEEquiv M h𝒜 m).map_eq_zero_iff, truncGEEquiv_πTruncGE,
    Submodule.Quotient.mk_eq_zero]

/-- An element of `τ^{≥ m} M` has degree `p` exactly when it is the image of an element of `M` of
degree `p`. -/
theorem mem_truncGE_grading_iff {m p : ℤ} {y : M.truncGE h𝒜 m} :
    y ∈ (M.truncGE h𝒜 m).grading p ↔ ∃ x ∈ M.grading p, M.πTruncGE h𝒜 m x = y := by
  rw [mem_truncGE_grading_iff_truncGEEquiv, mem_truncGEInternalGrading_piece_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← truncGEEquiv_πTruncGE, (truncGEEquiv M h𝒜 m).injective.eq_iff]

/-- Homogeneous projection commutes with the projection onto the quotient truncation. -/
@[simp]
theorem decompose_πTruncGE {m : ℤ} (x : M) (p : ℤ) :
    (decompose (M.truncGE h𝒜 m).grading (M.πTruncGE h𝒜 m x) p : M.truncGE h𝒜 m) =
      M.πTruncGE h𝒜 m (decompose M.grading x p) :=
  (DirectSum.map_decompose_shift M.grading (M.truncGE h𝒜 m).grading
    (M.πTruncGE h𝒜 m).toLinearMap.toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ (M.πTruncGE h𝒜 m).map_mem' hx) p x).symm

/-- Two morphisms out of `τ^{≥ m} M` agree when they agree on the image of `M`. -/
@[ext]
theorem truncGE_hom_ext {N : DGRightModuleCat.{uR, uA, uM} h} {m : ℤ}
    {f g : M.truncGE h𝒜 m ⟶ N} (hfg : M.πTruncGE h𝒜 m ≫ f = M.πTruncGE h𝒜 m ≫ g) : f = g :=
  hom_ext fun y ↦ by
    obtain ⟨x, rfl⟩ := πTruncGE_surjective m y
    rw [← comp_apply, hfg, comp_apply]

/-- The linear map underlying `truncGEDesc` sends the image of an element of `M` to its image. -/
private theorem liftQ_comp_truncGEEquiv_πTruncGE {N : DGRightModuleCat.{uR, uA, uM} h} {m : ℤ}
    (f : M ⟶ N) (hf : ∀ x ∈ M.truncGEKer h𝒜 m, f x = 0) (x : M) :
    ((M.truncGEKer h𝒜 m).liftQ f.toLinearMap (fun x hx ↦ LinearMap.mem_ker.2 (hf x hx)) ∘ₗ
      (truncGEEquiv M h𝒜 m).toLinearMap) (M.πTruncGE h𝒜 m x) = f.toLinearMap x := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, truncGEEquiv_πTruncGE,
    Submodule.liftQ_apply]

variable (M h𝒜) in
/-- The morphism `τ^{≥ m} M ⟶ N` induced by a morphism `M ⟶ N` which kills the kernel of the
quotient truncation. -/
noncomputable def truncGEDesc {N : DGRightModuleCat.{uR, uA, uM} h} {m : ℤ} (f : M ⟶ N)
    (hf : ∀ x ∈ M.truncGEKer h𝒜 m, f x = 0) : M.truncGE h𝒜 m ⟶ N where
  toLinearMap :=
    (M.truncGEKer h𝒜 m).liftQ f.toLinearMap (fun x hx ↦ LinearMap.mem_ker.2 (hf x hx)) ∘ₗ
      (truncGEEquiv M h𝒜 m).toLinearMap
  map_mem' hy := by
    obtain ⟨x, hx, rfl⟩ := mem_truncGE_grading_iff.1 hy
    rw [liftQ_comp_truncGEEquiv_πTruncGE f hf]
    exact f.map_mem' hx
  map_d' y := by
    obtain ⟨x, rfl⟩ := πTruncGE_surjective m y
    rw [map_d, liftQ_comp_truncGEEquiv_πTruncGE f hf, liftQ_comp_truncGEEquiv_πTruncGE f hf]
    exact f.map_d' x

/-- The morphism induced on `τ^{≥ m} M` sends the image of an element of `M` to its image. -/
@[simp]
theorem truncGEDesc_πTruncGE {N : DGRightModuleCat.{uR, uA, uM} h} {m : ℤ} (f : M ⟶ N)
    (hf : ∀ x ∈ M.truncGEKer h𝒜 m, f x = 0) (x : M) :
    M.truncGEDesc h𝒜 f hf (M.πTruncGE h𝒜 m x) = f x :=
  liftQ_comp_truncGEEquiv_πTruncGE f hf x

/-- **The universal property of the quotient truncation**: the morphism induced on `τ^{≥ m} M`
composes with the projection `M ⟶ τ^{≥ m} M` to the original morphism. -/
@[reassoc (attr := simp)]
theorem πTruncGE_truncGEDesc {N : DGRightModuleCat.{uR, uA, uM} h} {m : ℤ} (f : M ⟶ N)
    (hf : ∀ x ∈ M.truncGEKer h𝒜 m, f x = 0) :
    M.πTruncGE h𝒜 m ≫ M.truncGEDesc h𝒜 f hf = f :=
  hom_ext fun x ↦ by rw [comp_apply, truncGEDesc_πTruncGE]

/-- **The quotient truncation `τ^{≥ m} M` vanishes below the truncation degree.** -/
theorem truncGE_grading_eq_bot {m p : ℤ} (hp : p < m) : (M.truncGE h𝒜 m).grading p = ⊥ := by
  refine eq_bot_iff.2 fun y hy ↦ (Submodule.mem_bot R).2 ?_
  obtain ⟨x, hx, rfl⟩ := mem_truncGE_grading_iff.1 hy
  exact πTruncGE_eq_zero_iff.2 (mem_truncGEKer_of_lt hx hp)

/-- The terms of the underlying complex of `τ^{≥ m} M` below the truncation degree are zero. -/
theorem subsingleton_truncGE_toCochainComplex_X {m p : ℤ} (hp : p < m) :
    Subsingleton ((M.truncGE h𝒜 m).toCochainComplex.X p) :=
  subsingleton_gradedCochainComplex_X (truncGE_grading_eq_bot hp)

variable (M h𝒜) in
/-- The projection `τ^{≥ m} M ⟶ τ^{≥ m'} M` of quotient truncations for `m ≤ m'`. -/
noncomputable def truncGEProjection {m m' : ℤ} (hmm' : m ≤ m') :
    M.truncGE h𝒜 m ⟶ M.truncGE h𝒜 m' :=
  M.truncGEDesc h𝒜 (M.πTruncGE h𝒜 m') fun _ hx ↦ πTruncGE_eq_zero_iff.2 (truncGEKer_mono hmm' hx)

/-- The projection of quotient truncations sends the image of an element of `M` to its image. -/
@[simp]
theorem truncGEProjection_πTruncGE {m m' : ℤ} (hmm' : m ≤ m') (x : M) :
    M.truncGEProjection h𝒜 hmm' (M.πTruncGE h𝒜 m x) = M.πTruncGE h𝒜 m' x :=
  truncGEDesc_πTruncGE _ _ x

/-- The projections of quotient truncations are compatible with the projections from `M`. -/
@[reassoc (attr := simp)]
theorem πTruncGE_truncGEProjection {m m' : ℤ} (hmm' : m ≤ m') :
    M.πTruncGE h𝒜 m ≫ M.truncGEProjection h𝒜 hmm' = M.πTruncGE h𝒜 m' :=
  πTruncGE_truncGEDesc _ _

/-- The projection of a quotient truncation onto itself is the identity. -/
@[simp]
theorem truncGEProjection_refl (m : ℤ) :
    M.truncGEProjection h𝒜 (le_refl m) = 𝟙 (M.truncGE h𝒜 m) :=
  truncGE_hom_ext (by rw [πTruncGE_truncGEProjection, Category.comp_id])

/-- The projections of quotient truncations compose. -/
@[reassoc (attr := simp)]
theorem truncGEProjection_comp_truncGEProjection {m m' m'' : ℤ} (hmm' : m ≤ m')
    (hm'm'' : m' ≤ m'') :
    M.truncGEProjection h𝒜 hmm' ≫ M.truncGEProjection h𝒜 hm'm'' =
      M.truncGEProjection h𝒜 (hmm'.trans hm'm'') :=
  truncGE_hom_ext (by
    rw [πTruncGE_truncGEProjection_assoc, πTruncGE_truncGEProjection, πTruncGE_truncGEProjection])

/-! ### Cohomology of the quotient truncation -/

/-- **The cohomology of the quotient truncation vanishes below the truncation degree.** -/
theorem cohomologyGrading_truncGE_eq_bot {m p : ℤ} (hp : p < m) :
    (M.truncGE h𝒜 m).isDGRightModule.cohomologyGrading p = ⊥ :=
  (M.truncGE h𝒜 m).isDGRightModule.cohomologyGrading_eq_bot_of_grading_eq_bot
    (truncGE_grading_eq_bot hp)

/-- **In degrees `p ≥ m` the projection onto the quotient truncation is surjective on
cohomology.** A representative in `M` of a cycle of `τ^{≥ m} M` of degree `p ≥ m` is a cycle,
since its differential has degree `p + 1 > m` and lies in `truncGEKer`. -/
theorem exists_cohomologyMap_πTruncGE_eq {m p : ℤ} (hp : m ≤ p)
    {x : (M.truncGE h𝒜 m).isDGRightModule.Cohomology}
    (hx : x ∈ (M.truncGE h𝒜 m).isDGRightModule.cohomologyGrading p) :
    ∃ y ∈ M.isDGRightModule.cohomologyGrading p,
      DGRightModuleHom.cohomologyMap (M.πTruncGE h𝒜 m) y = x := by
  obtain ⟨z, hz, rfl⟩ := (M.truncGE h𝒜 m).isDGRightModule.mem_cohomologyGrading.1 hx
  obtain ⟨w, hw, hwz⟩ := mem_truncGE_grading_iff.1 hz
  have hdw : M.differential w = 0 := by
    have hK : M.differential w ∈ M.truncGEKer h𝒜 m := by
      rw [← πTruncGE_eq_zero_iff, ← map_d, hwz]
      exact (M.truncGE h𝒜 m).isDGRightModule.mem_cycles.1 z.property
    exact ((mem_truncGEKer_iff_of_mem (M.isDGRightModule.isHomogeneous.map_mem hw)).1 hK).1
      (by omega)
  refine ⟨Submodule.Quotient.mk ⟨w, M.isDGRightModule.mem_cycles.2 hdw⟩,
    IsDGRightModule.quotientMk_mem_cohomologyGrading _ hw, ?_⟩
  rw [DGRightModuleHom.cohomologyMap_mk]
  exact congrArg _ (Subtype.ext (by rw [DGRightModuleHom.cyclesMap_apply_coe]; exact hwz))

/-- **In degrees `p ≥ m` the projection onto the quotient truncation is injective on
cohomology.** A cycle of `M` of degree `p ≥ m` whose image in `τ^{≥ m} M` bounds differs from a
coboundary by an element of `truncGEKer` of degree `p`, which is a coboundary. Together with
`exists_cohomologyMap_πTruncGE_eq` this gives `H^p(M) ≅ H^p(τ^{≥ m} M)` for `p ≥ m`. -/
theorem cohomologyMap_πTruncGE_eq_zero_iff {m p : ℤ} (hp : m ≤ p)
    {x : M.isDGRightModule.Cohomology} (hx : x ∈ M.isDGRightModule.cohomologyGrading p) :
    DGRightModuleHom.cohomologyMap (M.πTruncGE h𝒜 m) x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  obtain ⟨z, hz, rfl⟩ := M.isDGRightModule.mem_cohomologyGrading.1 hx
  rw [DGRightModuleHom.cohomologyMap_mk, IsDGRightModule.quotientMk_eq_zero_iff,
    IsDGRightModule.mem_boundaries, DGRightModuleHom.cyclesMap_apply_coe] at h0
  obtain ⟨w, hw⟩ := h0
  obtain ⟨y, rfl⟩ := πTruncGE_surjective m w
  rw [IsDGRightModule.quotientMk_eq_zero_iff, IsDGRightModule.mem_boundaries]
  -- The component of degree `p` of `z - d y` is `z - d y_{p - 1}`, and it lies in `truncGEKer`.
  have hK : (z : M) - M.differential y ∈ M.truncGEKer h𝒜 m := by
    rw [← πTruncGE_eq_zero_iff, map_sub, ← map_d, hw, sub_self]
  have hKp := M.isHomogeneous_truncGEKer h𝒜 m p hK
  have hcomp : (decompose M.grading ((z : M) - M.differential y) p : M) =
      (z : M) - M.differential (decompose M.grading y (p - 1)) := by
    rw [decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub, decompose_of_mem_same M.grading hz,
      M.isDGRightModule.map_decompose, sub_add_cancel]
  rw [hcomp] at hKp
  have hmem : (z : M) - M.differential (decompose M.grading y (p - 1)) ∈
      LinearMap.range M.differential := by
    have hdy := M.isDGRightModule.isHomogeneous.map_mem
      (SetLike.coe_mem (decompose M.grading y (p - 1)))
    rw [sub_add_cancel] at hdy
    have hdeg := sub_mem hz hdy
    have := (mem_truncGEKer_iff_of_mem hdeg).1 hKp
    rcases lt_or_eq_of_le hp with hlt | rfl
    · rw [this.1 hlt]
      exact zero_mem _
    · exact this.2 rfl
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u + decompose M.grading y (p - 1), by rw [map_add, hu, sub_add_cancel]⟩

/-- **The projection onto the quotient truncation is a quasi-isomorphism when the cohomology of `M`
vanishes below the truncation degree.** -/
theorem isQuasiIso_πTruncGE {m : ℤ}
    (hM : ∀ p < m, M.isDGRightModule.cohomologyGrading p = ⊥) :
    IsQuasiIso (M.πTruncGE h𝒜 m) := by
  refine (DGRightModuleHom.isQuasiIso_iff_forall_exists _).2 fun x w hdx hxw ↦ ?_
  obtain ⟨y, rfl⟩ := πTruncGE_surjective m w
  -- `x - d y` is a cycle in `truncGEKer`, so it is `d t` for some `t` in `truncGEKer`.
  have hK : x - M.differential y ∈ M.truncGEKer h𝒜 m := by
    rw [← πTruncGE_eq_zero_iff, map_sub, ← map_d]
    exact sub_eq_zero.2 hxw
  obtain ⟨t, ht, htx⟩ := exists_mem_truncGEKer_differential_eq hM hK
    (by rw [map_sub, hdx, M.isDGRightModule.sq_zero, sub_zero])
  refine ⟨y + t, 0, by rw [map_add, htx, add_sub_cancel], ?_⟩
  rw [map_zero, add_zero, map_add, πTruncGE_eq_zero_iff.2 ht, add_zero]

end TruncGE

/-! ### The stupid truncation -/

section StupidTrunc

variable (M) in
/-- The **stupid truncation** `σ^{≥ m} M` of a DG right module, as an `R`-submodule: the elements
whose homogeneous components vanish in every degree below `m`. In the homological grading of
chains, with `m = -k`, these are the elements of degree at most `k`. It is a subcomplex
(`TauCeti.DGRightModuleCat.differential_mem_stupidTruncGESubmodule`), but in general not a sub-DG
module (`TauCeti.DGRightModuleCat.forall_op_smul_mem_stupidTruncGESubmodule_iff`). -/
def stupidTruncGESubmodule (m : ℤ) : Submodule R M where
  carrier := {x | ∀ p < m, (decompose M.grading x p : M) = 0}
  add_mem' {x y} hx hy p hp := by simp [decompose_add, hx p hp, hy p hp]
  zero_mem' := by simp
  smul_mem' r x hx p hp := by simp [decompose_smul, DirectSum.smul_apply, hx p hp]

/-- Membership in `σ^{≥ m} M`: the components of degree below `m` vanish. -/
theorem mem_stupidTruncGESubmodule {m : ℤ} {x : M} :
    x ∈ M.stupidTruncGESubmodule m ↔ ∀ p < m, (decompose M.grading x p : M) = 0 :=
  Iff.rfl

/-- A homogeneous element of degree at least `m` lies in the stupid truncation `σ^{≥ m} M`. -/
theorem mem_stupidTruncGESubmodule_of_le {m p : ℤ} {x : M} (hx : x ∈ M.grading p)
    (hmp : m ≤ p) : x ∈ M.stupidTruncGESubmodule m := fun _ _ ↦
  decompose_of_mem_ne M.grading hx (by omega)

/-- **The stupid truncation is a subcomplex**: the differential raises degrees, so it preserves the
elements with no components below `m`. -/
theorem differential_mem_stupidTruncGESubmodule {m : ℤ} {x : M}
    (hx : x ∈ M.stupidTruncGESubmodule m) : M.differential x ∈ M.stupidTruncGESubmodule m := by
  intro p hp
  rw [← sub_add_cancel p 1, ← M.isDGRightModule.map_decompose, hx (p - 1) (by omega), map_zero]

variable (h) in
/-- **The stupid truncation of the free module of rank one is a sub-DG module only when it is
everything.** For a DG algebra `A` acting on itself by right multiplication and `m ≤ 0`, the stupid
truncation `σ^{≥ m} A` is stable under the right action exactly when `A` vanishes in every degree
below `m`. It contains the unit, of degree `0`, whose product with an element of degree `p < m` is
that element.

So, unlike the canonical truncation (`TauCeti.DGRightModuleCat.truncLESubmodule`), the stupid
truncation is not a sub-DG module of an algebra that does not vanish below `m`, such as the chains
on the Moore loops of a sphere. -/
theorem forall_op_smul_mem_stupidTruncGESubmodule_iff {m : ℤ} (hm : m ≤ 0) :
    (∀ (a : A) (x : DGRightModuleCat.of h.isDGRightModule),
      x ∈ (DGRightModuleCat.of h.isDGRightModule).stupidTruncGESubmodule m →
        op a • x ∈ (DGRightModuleCat.of h.isDGRightModule).stupidTruncGESubmodule m) ↔
      ∀ p < m, 𝒜 p = ⊥ := by
  refine ⟨fun H p hp ↦ (Submodule.eq_bot_iff _).2 fun a ha ↦ ?_, fun H a x _ p hp ↦ ?_⟩
  · -- The unit lies in `σ^{≥ m} A`, and `1 · a = a` has its component of degree `p` equal to `a`.
    have h1 := H a 1 (mem_stupidTruncGESubmodule_of_le
      (M := DGRightModuleCat.of h.isDGRightModule) SetLike.GradedOne.one_mem hm) p hp
    rwa [op_smul_eq_mul, one_mul, decompose_of_mem_same 𝒜 ha] at h1
  · exact (Submodule.mem_bot R).1 (H p hp ▸ (decompose 𝒜 (op a • x) p).property)

end StupidTrunc

end DGRightModuleCat

end TauCeti
