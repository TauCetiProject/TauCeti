/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Filtration
public import TauCeti.Algebra.Homology.Curved.Module.Right.FirstKind
public import TauCeti.Algebra.Homology.Curved.Module.Right.GlobalDimension

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Homology.DG.Module.Right.Truncation

/-!
# Acyclic modules of the first and second kind at curvature zero

Let `(A, d)` be a DG algebra, regarded as a curved DG algebra of curvature zero. Absolutely
acyclic modules are acyclic, but an acyclic module need not be absolutely acyclic: over the graded
algebra `k[t]/(t²)` with `t` in degree zero and `d = 0`, the periodic complex
`⋯ ⟶ k[t]/(t²) ⟶ k[t]/(t²) ⟶ ⋯` with all differentials multiplication by `t` is acyclic, but it is
not absolutely acyclic, since it is graded-projective and not contractible.

This file proves **Positselski's Theorem 7.8(b)** for right modules: if every graded right
`A`-module has projective dimension `< n`, and either

* `A` vanishes in positive degrees, or
* `A` vanishes in negative degrees and in degree one, and `A⁰` is a semisimple ring,

then the acyclic modules are exactly the absolutely acyclic ones, hence, by Theorem 7.8(a), exactly
the coacyclic and exactly the contraacyclic ones, and the absolute derived category is the derived
category of the first kind.

The proof filters an acyclic module `M` by acyclic submodules whose successive quotients live in
two neighbouring degrees. In the first case these are the canonical truncations `τ^{≤ n} M`. In the
second case they are `Cⁿ ⊕ ⨁_{i > n} Mⁱ`, where `Cⁿ` is an `A⁰`-linear complement of the cycles in
`Mⁿ`. An acyclic module living in two neighbouring degrees is contractible as soon as `A¹ = 0`,
and the filtration is convergent, so `M` lies in every triangulated subcategory of the homotopy
category which contains the totalizations of short exact sequences and is closed under countable
coproducts and products. This part of the argument needs no homological dimension.

## Main results

* `TauCeti.CurvedDGRightModuleCat.isZero_homotopy_of_acyclic_of_grading_eq_bot`: when `A¹ = 0`,
  an acyclic module living in two neighbouring degrees is contractible.
* `TauCeti.CurvedDGRightModuleCat.acyclic_le_of_forall_pos_eq_bot` and
  `TauCeti.CurvedDGRightModuleCat.acyclic_le_of_isSemisimpleRing`: in each of the two cases, the
  acyclic modules lie in every triangulated subcategory as above.
* `TauCeti.CurvedDGRightModuleCat.acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`,
  `TauCeti.CurvedDGRightModuleCat.acyclic_eq_coacyclic_of_hasProjectiveDimensionLT` and
  `TauCeti.CurvedDGRightModuleCat.acyclic_eq_contraacyclic_of_hasProjectiveDimensionLT`:
  Theorem 7.8(b).
* `AbsoluteDerivedCategory.isEquivalence_toDerived_of_hasProjectiveDimensionLT`: the comparison
  functor from the absolute derived category to the derived category is an equivalence.

## References

* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6, Theorem 7.8(b).
* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Sections 3.4 and 3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum MulOpposite

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsCurvedDGAlgebra 𝒜 d 0} {M : CurvedDGRightModuleCat.{u, u, u} h}

/-! ### Acyclic modules in two neighbouring degrees -/

section TwoDegrees

variable {p : ℤ} (h𝒜 : 𝒜 1 = ⊥) (hM : acyclic R h (DGHomotopyCategory.of R M))
  (hp : ∀ i, i ≠ p → i ≠ p + 1 → M.grading i = ⊥)

include h𝒜 hp in
/-- The lower of the two degrees is stable under the right action. -/
private theorem smul_mem_grading_of_two (a : Aᵐᵒᵖ) {x : M} (hx : x ∈ M.grading p) :
    a • x ∈ M.grading p := by
  obtain ⟨a, rfl⟩ := op_surjective a
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => rw [MulOpposite.op_add, add_smul]; exact add_mem ha hb
  | @homogeneous j a =>
    have hax : op (a : A) • x ∈ M.grading (p + j) := op_smul_mem_of_mem_graded a.property hx
    rcases eq_or_ne j 0 with rfl | h0
    · rwa [add_zero] at hax
    · rcases eq_or_ne j 1 with rfl | h1
      · have ha : (a : A) = 0 := by simpa [h𝒜] using a.property
        rw [ha, MulOpposite.op_zero, zero_smul]
        exact zero_mem _
      · rw [hp _ (by omega) (by omega), Submodule.mem_bot] at hax
        rw [hax]
        exact zero_mem _

include hM hp in
/-- An element of the lower degree with boundary of the lower degree vanishes. -/
private theorem eq_zero_of_differential_mem_of_two {v : M} (hv : v ∈ M.grading p)
    (hdv : M.differential v ∈ M.grading p) : v = 0 := by
  have h0 : M.differential v = 0 := by
    rw [← decompose_of_mem_same _ hdv]
    exact decompose_of_mem_ne _ (M.isCurvedDGRightModule.isHomogeneous.map_mem hv) (by omega)
  obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hM hv h0
  rw [hp _ (by omega) (by omega), Submodule.mem_bot] at hy
  rw [hy, map_zero]

include hM hp in
/-- Every element is the sum of the boundary of an element of the lower degree and an element of
the lower degree. -/
private theorem exists_sub_differential_mem_of_two (x : M) :
    ∃ v ∈ M.grading p, x - M.differential v ∈ M.grading p := by
  induction x using Decomposition.inductionOn M.grading with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y hx hy =>
    obtain ⟨v, hv, hxv⟩ := hx
    obtain ⟨v', hv', hyv⟩ := hy
    exact ⟨v + v', add_mem hv hv', by
      rw [map_add, add_sub_add_comm]
      exact add_mem hxv hyv⟩
  | @homogeneous i x =>
    obtain ⟨x, hx⟩ := x
    rcases eq_or_ne i p with rfl | h0
    · exact ⟨0, zero_mem _, by simpa using hx⟩
    · rcases eq_or_ne i (p + 1) with rfl | h1
      · have hdx : M.differential x = 0 := by
          have := M.isCurvedDGRightModule.isHomogeneous.map_mem hx
          rwa [hp _ (by omega) (by omega), Submodule.mem_bot] at this
        obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hM hx hdx
        exact ⟨y, by rwa [add_sub_cancel_right] at hy, by simp⟩
      · rw [hp i h0 h1, Submodule.mem_bot] at hx
        exact ⟨0, zero_mem _, by simp [hx]⟩

include h𝒜 hM hp in
/-- **Two-term acyclic modules are contractible.** Suppose that the algebra vanishes in degree one.
Then an acyclic module concentrated in the degrees `p` and `p + 1` is contractible: the inverse of
the differential `Mᵖ ⟶ Mᵖ⁺¹` is a contraction. -/
theorem isZero_homotopy_of_acyclic_of_grading_eq_bot : IsZero (DGHomotopyCategory.of R M) := by
  choose k hk hxk using exists_sub_differential_mem_of_two hM hp
  -- `k x` is the unique element of degree `p` whose boundary is `x` up to degree `p`.
  have huniq {x v : M} (hv : v ∈ M.grading p) (hxv : x - M.differential v ∈ M.grading p) :
      k x = v := by
    refine sub_eq_zero.1 (eq_zero_of_differential_mem_of_two hM hp (sub_mem (hk x) hv) ?_)
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact sub_mem hxv (hxk x)
  let K : M →ₗ[Aᵐᵒᵖ] M :=
    { toFun := k
      map_add' := fun x y ↦ huniq (add_mem (hk x) (hk y)) (by
        rw [map_add, add_sub_add_comm]
        exact add_mem (hxk x) (hxk y))
      map_smul' := fun a x ↦ huniq (smul_mem_grading_of_two h𝒜 hp a (hk x)) (by
        obtain ⟨a, rfl⟩ := op_surjective a
        rw [RingHom.id_apply, M.isCurvedDGRightModule.leibniz (hk x), ← sub_sub, ← smul_sub,
          Units.smul_def]
        exact sub_mem (smul_mem_grading_of_two h𝒜 hp _ (hxk x))
          (zsmul_mem (smul_mem_grading_of_two h𝒜 hp _ (hk x)) _)) }
  refine (isZero_homotopy_iff_exists_contraction M).2 ⟨⟨K, ?_⟩, fun x ↦ ?_⟩
  · rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro i x hx
    -- The value of the cochain `K` is `k`; the subtype projection hides this from `rw`.
    change k x ∈ M.grading (i + -1)
    rcases eq_or_ne i (p + 1) with rfl | h1
    · rw [add_neg_cancel_right]
      exact hk x
    · have hxp : x ∈ M.grading p := by
        rcases eq_or_ne i p with rfl | h0
        · exact hx
        · rw [hp i h0 h1, Submodule.mem_bot] at hx
          rw [hx]
          exact zero_mem _
      rw [huniq (zero_mem _) (by simpa using hxp)]
      exact zero_mem _
  · -- As above, the value of the cochain `K` is `k`.
    change M.differential (k x) + k (M.differential x) = x
    rw [huniq (x := M.differential x) (hxk x) (by simp [M.isCurvedDGRightModule.sq_eq]),
      add_sub_cancel]

end TwoDegrees

/-! ### Filtrations by acyclic submodules -/

/-- A curved submodule is acyclic as soon as each of its homogeneous cycles is the boundary of one
of its elements. -/
theorem acyclic_ofSubmodule {U : Submodule Aᵐᵒᵖ M} (hU : U.IsHomogeneous M.grading)
    (hd : ∀ x ∈ U, M.differential x ∈ U)
    (hex : ∀ p, ∀ x ∈ M.grading p, x ∈ U → M.differential x = 0 → ∃ y ∈ U, M.differential y = x) :
    acyclic R h (DGHomotopyCategory.of R (ofSubmodule U hU hd)) := by
  classical
  refine (acyclic_iff_forall_exists _).2 fun x hx ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : M, z = ofSubmoduleEquiv U hU hd x := ⟨_, rfl⟩
  have hzU : z ∈ U := hz ▸ SetLike.coe_mem _
  have hdz : M.differential z = 0 := by
    rw [hz, ← coe_ofSubmoduleEquiv_differential, hx, map_zero, ZeroMemClass.coe_zero]
  have hcomp (p : ℤ) : ∃ y ∈ U, M.differential y = decompose M.grading z p :=
    hex p _ (SetLike.coe_mem _) (hU p hzU) (by
      rw [M.isCurvedDGRightModule.map_decompose, hdz, decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero])
  choose y hyU hy using hcomp
  refine ⟨(ofSubmoduleEquiv U hU hd).symm ⟨∑ p ∈ (decompose M.grading z).support, y p,
    sum_mem fun p _ ↦ hyU p⟩, (ofSubmoduleEquiv U hU hd).injective <| Subtype.ext ?_⟩
  rw [coe_ofSubmoduleEquiv_differential, LinearEquiv.apply_symm_apply, map_sum,
    Finset.sum_congr rfl fun p _ ↦ hy p, sum_support_decompose, hz]

/-! ### Complements of the cycles and lower truncations -/

/-- When `A¹ = 0` and `A⁰` is semisimple, the cycles of degree `k` have a complement in `Mᵏ` which
is stable under `A⁰`. -/
private theorem exists_complement_cycles (h𝒜 : 𝒜 1 = ⊥) [IsSemisimpleRing (𝒜 0)]
    (M : CurvedDGRightModuleCat.{u, u, u} h) (k : ℤ) :
    ∃ C : AddSubgroup M, (∀ a ∈ 𝒜 0, ∀ x ∈ C, op a • x ∈ C) ∧ (∀ x ∈ C, x ∈ M.grading k) ∧
      (∀ x ∈ C, M.differential x = 0 → x = 0) ∧
        ∀ x ∈ M.grading k, ∃ c ∈ C, M.differential c = M.differential x := by
  -- Regard `M` as a module over `A⁰` by restriction.
  let φ : (𝒜 0)ᵐᵒᵖ →+* Aᵐᵒᵖ := (SetLike.GradeZero.subring 𝒜).subtype.op
  let : Module (𝒜 0)ᵐᵒᵖ M := Module.compHom M φ
  have hsmul (a : (𝒜 0)ᵐᵒᵖ) (x : M) : a • x = op (a.unop : A) • x := rfl
  let N : Submodule (𝒜 0)ᵐᵒᵖ M :=
    { (M.grading k).toAddSubmonoid with
      smul_mem' := fun a x hx ↦ by
        have := op_smul_mem_of_mem_graded a.unop.property (show x ∈ M.grading k from hx)
        rwa [add_zero] at this }
  let Z : Submodule (𝒜 0)ᵐᵒᵖ M :=
    { (LinearMap.ker M.differential).toAddSubmonoid with
      smul_mem' := fun a x hx ↦ by
        have ha : d (a.unop : A) = 0 := by simpa [h𝒜] using h.map_mem a.unop.property
        have hd := M.isCurvedDGRightModule.leibniz_of_map_eq_zero x ha
        rw [show M.differential x = 0 from hx, smul_zero, ← hsmul] at hd
        exact hd }
  obtain ⟨C, hC⟩ := exists_isCompl (N ⊓ Z)
  refine ⟨(N ⊓ C).toAddSubgroup, fun a ha x hx ↦ (N ⊓ C).smul_mem (op ⟨a, ha⟩) hx,
    fun x hx ↦ hx.1, fun x hx hdx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Submodule.mem_bot (𝒜 0)ᵐᵒᵖ).1 (hC.disjoint.le_bot ⟨⟨hx.1, hdx⟩, hx.2⟩)
  · obtain ⟨z, hz, c, hc, hzc⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top : x ∈ N ⊓ Z ⊔ C)
    refine ⟨c, ⟨?_, hc⟩, ?_⟩
    · rw [eq_sub_iff_add_eq'.2 hzc]
      exact N.sub_mem hx hz.1
    · rw [← hzc, map_add, show M.differential z = 0 from hz.2, zero_add]

section LowerTruncation

variable {k : ℤ} {C : AddSubgroup M}

variable (M k C) in
/-- The elements of `M` whose components below degree `k` vanish and whose component of degree `k`
lies in `C`. -/
private def lowerCarrier : AddSubmonoid M where
  carrier := {x | (∀ p, p < k → (decompose M.grading x p : M) = 0) ∧
    (decompose M.grading x k : M) ∈ C}
  add_mem' {x y} hx hy := ⟨fun p hp ↦ by simp [decompose_add, hx.1 p hp, hy.1 p hp], by
    simpa [decompose_add] using add_mem hx.2 hy.2⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩

/-- A homogeneous element of degree `p` lies in `lowerCarrier M k C` exactly when it vanishes if
`p < k` and lies in `C` if `p = k`. -/
private theorem mem_lowerCarrier_iff {p : ℤ} {x : M} (hx : x ∈ M.grading p) :
    x ∈ lowerCarrier M k C ↔ (p < k → x = 0) ∧ (p = k → x ∈ C) := by
  refine ⟨fun hxC ↦ ⟨fun hp ↦ ?_, ?_⟩, fun hxC ↦ ⟨fun q hq ↦ ?_, ?_⟩⟩
  · simpa [decompose_of_mem_same M.grading hx] using hxC.1 p hp
  · rintro rfl
    simpa [decompose_of_mem_same M.grading hx] using hxC.2
  · rcases eq_or_ne p q with rfl | hpq
    · simp [hxC.1 hq]
    · exact decompose_of_mem_ne M.grading hx hpq
  · rcases eq_or_ne p k with rfl | hpk
    · simpa [decompose_of_mem_same M.grading hx] using hxC.2 rfl
    · simp [decompose_of_mem_ne M.grading hx hpk]

/-- The homogeneous components of an element of `lowerCarrier M k C` lie in it. -/
private theorem decompose_mem_lowerCarrier {x : M} (hx : x ∈ lowerCarrier M k C) (p : ℤ) :
    (decompose M.grading x p : M) ∈ lowerCarrier M k C :=
  (mem_lowerCarrier_iff (SetLike.coe_mem _)).2 ⟨hx.1 p, fun hp ↦ hp ▸ hx.2⟩

/-- `lowerCarrier M k C` is stable under the differential, which raises degrees. -/
private theorem differential_mem_lowerCarrier {x : M} (hx : x ∈ lowerCarrier M k C) :
    M.differential x ∈ lowerCarrier M k C := by
  have hzero (p : ℤ) (hp : p ≤ k) : (decompose M.grading (M.differential x) p : M) = 0 := by
    have := M.isCurvedDGRightModule.map_decompose (p - 1) x
    rwa [hx.1 _ (by omega), map_zero, sub_add_cancel, eq_comm] at this
  exact ⟨fun p hp ↦ hzero p hp.le, by rw [hzero k le_rfl]; exact zero_mem C⟩

/-- Over a nonnegatively graded algebra, `lowerCarrier M k C` is a right submodule as soon as `C`
is stable under the degree zero part. -/
private def lowerTruncation (h𝒜 : ∀ p, p < 0 → 𝒜 p = ⊥)
    (hC : ∀ a ∈ 𝒜 0, ∀ x ∈ C, op a • x ∈ C) : Submodule Aᵐᵒᵖ M :=
  { lowerCarrier M k C with
    smul_mem' := fun a x hx ↦ by
      classical
      -- State the goal for the additive submonoid, whose membership lemmas are used below.
      change a • x ∈ lowerCarrier M k C
      rw [← sum_support_decompose M.grading x, Finset.smul_sum]
      refine sum_mem fun i _ ↦ ?_
      have hi := (mem_lowerCarrier_iff (SetLike.coe_mem _)).1 (decompose_mem_lowerCarrier hx i)
      obtain ⟨a, rfl⟩ := op_surjective a
      induction a using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add a b ha hb => rw [MulOpposite.op_add, add_smul]; exact add_mem ha hb
      | @homogeneous j a =>
        rcases lt_trichotomy j 0 with hj | rfl | hj
        · have ha : (a : A) = 0 := by simpa [h𝒜 j hj] using a.property
          rw [ha, MulOpposite.op_zero, zero_smul]
          exact zero_mem _
        · rw [mem_lowerCarrier_iff (op_smul_mem_of_mem_graded a.property (SetLike.coe_mem _)),
            add_zero]
          exact ⟨fun hk ↦ by rw [hi.1 hk, smul_zero], fun hk ↦ hC _ a.property _ (hi.2 hk)⟩
        · rw [mem_lowerCarrier_iff (op_smul_mem_of_mem_graded a.property (SetLike.coe_mem _))]
          exact ⟨fun hk ↦ by rw [hi.1 (by omega), smul_zero], fun hk ↦ by
            rw [hi.1 (by omega), smul_zero]; exact zero_mem C⟩ }

end LowerTruncation

section Filtration

variable (Q : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)))
  [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
  [Q.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))] (hQ : totalizations R h ≤ Q)

include hQ

/-- Suppose that the algebra vanishes in degree one. If a module has a convergent filtration by
acyclic submodules in which consecutive stages `F n ⊆ F (n + 1)` differ only in the degrees `e n`
and `e n + 1`, then the module lies in `Q`. -/
private theorem prop_of_acyclic_filtration (h𝒜 : 𝒜 1 = ⊥) {F : ℤ → Submodule Aᵐᵒᵖ M}
    (hF : ∀ n, (F n).IsHomogeneous M.grading) (hd : ∀ n, ∀ x ∈ F n, M.differential x ∈ F n)
    (hmono : Monotone F) (hbot : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n → x = 0)
    (htop : ∀ p, ∃ n, ∀ x ∈ M.grading p, x ∈ F n)
    (hac : ∀ n, acyclic R h (DGHomotopyCategory.of R (ofSubmodule (F n) (hF n) (hd n))))
    (e : ℤ → ℤ) (he : ∀ n i, i ≠ e n → i ≠ e n + 1 → ∀ x ∈ M.grading i, x ∈ F (n + 1) → x ∈ F n) :
    Q (DGHomotopyCategory.of R M) := by
  refine prop_of_filtration Q hF hd hmono hQ hbot htop fun n ↦ ?_
  have hinj := closedHom_ofSubmoduleInclusion_injective (hF n) (hd n) (hF (n + 1)) (hd (n + 1))
    (hmono (lt_add_one n).le)
  refine (prop_cone_iff_prop_cokernelObj Q hQ hinj).2 (Q.prop_of_isZero ?_)
  refine isZero_homotopy_of_acyclic_of_grading_eq_bot h𝒜
    ((prop_cone_iff_prop_cokernelObj _ (totalizations_le_acyclic R h) hinj).1
      (prop_cone _ _ (hac n) (hac (n + 1)))) (p := e n) fun i h0 h1 ↦
        cokernelObj_grading_eq_bot _ fun x hx ↦ ?_
  rw [mem_range_closedHom_ofSubmoduleInclusion_iff]
  exact he n i h0 h1 _ ((mem_ofSubmodule_grading_iff _ _ _).1 hx) (SetLike.coe_mem _)

/-- **Acyclic modules over a nonpositively graded DG algebra.** Suppose that the algebra vanishes
in positive degrees. Then every acyclic module lies in every isomorphism-closed triangulated
subcategory of the homotopy category which contains the totalizations of short exact sequences and
is closed under countable coproducts and products. -/
theorem acyclic_le_of_forall_pos_eq_bot (h𝒜 : ∀ p, 0 < p → 𝒜 p = ⊥) : acyclic R h ≤ Q := by
  intro X hX
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
  -- The canonical truncations of the DG module `M`.
  let F (n : ℤ) : Submodule Aᵐᵒᵖ M := M.toDG.truncLESubmodule h𝒜 n
  have hmem {n p : ℤ} {x : M} (hx : x ∈ M.grading p) :
      x ∈ F n ↔ (n < p → x = 0) ∧ (p = n → M.differential x = 0) :=
    DGRightModuleCat.mem_truncLESubmodule_iff_of_mem (M := M.toDG) hx
  have hF (n : ℤ) : (F n).IsHomogeneous M.grading :=
    DGRightModuleCat.isHomogeneous_truncLESubmodule M.toDG h𝒜 n
  have hd (n : ℤ) : ∀ x ∈ F n, M.differential x ∈ F n := fun x hx ↦
    DGRightModuleCat.differential_mem_truncLESubmodule (M := M.toDG) hx
  refine prop_of_acyclic_filtration Q hQ (h𝒜 1 one_pos) hF hd
    (DGRightModuleCat.truncLESubmodule_mono (M := M.toDG))
    (fun p ↦ ⟨p - 1, fun x hx hxF ↦ ((hmem hx).1 hxF).1 (by omega)⟩)
    (fun p ↦ ⟨p + 1, fun x hx ↦ (hmem hx).2 ⟨by omega, by omega⟩⟩)
    (fun n ↦ acyclic_ofSubmodule (hF n) (hd n) fun p x hx hxF hdx ↦ ?_) id
    fun n i h0 h1 x hx hxF ↦ ?_
  · rcases lt_or_ge n p with hnp | hpn
    · exact ⟨0, zero_mem _, by rw [((hmem hx).1 hxF).1 hnp, map_zero]⟩
    · obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hX hx hdx
      exact ⟨y, (hmem hy).2 ⟨by omega, by omega⟩, rfl⟩
  · simp only [id_eq] at h0 h1
    exact (hmem hx).2 ⟨fun _ ↦ ((hmem hx).1 hxF).1 (by omega), fun hin ↦ absurd hin h0⟩

/-- **Acyclic modules over a nonnegatively graded DG algebra with semisimple degree zero part.**
Suppose that the algebra vanishes in negative degrees and in degree one, and that its degree zero
part is a semisimple ring. Then every acyclic module lies in every isomorphism-closed triangulated
subcategory of the homotopy category which contains the totalizations of short exact sequences and
is closed under countable coproducts and products. -/
theorem acyclic_le_of_isSemisimpleRing (h𝒜 : ∀ p, p < 0 → 𝒜 p = ⊥) (h𝒜₁ : 𝒜 1 = ⊥)
    [IsSemisimpleRing (𝒜 0)] : acyclic R h ≤ Q := by
  intro X hX
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
  choose C hC hCk hCz hCd using exists_complement_cycles h𝒜₁ M
  -- The submodules `C k ⊕ ⨁_{i > k} Mⁱ`, which increase with `n = -k`.
  let F (n : ℤ) : Submodule Aᵐᵒᵖ M := lowerTruncation (k := -n) h𝒜 (hC (-n))
  have hmem {n p : ℤ} {x : M} (hx : x ∈ M.grading p) :
      x ∈ F n ↔ (p < -n → x = 0) ∧ (p = -n → x ∈ C (-n)) := mem_lowerCarrier_iff hx
  have hF (n : ℤ) : (F n).IsHomogeneous M.grading := fun p _ hx ↦ decompose_mem_lowerCarrier hx p
  have hd (n : ℤ) : ∀ x ∈ F n, M.differential x ∈ F n := fun x hx ↦
    differential_mem_lowerCarrier hx
  have hmono : Monotone F := fun a b hab x hx ↦ by
    rcases hab.eq_or_lt with rfl | hab
    · exact hx
    · refine ⟨fun p hp ↦ hx.1 p (by omega), ?_⟩
      rw [hx.1 (-b) (by omega)]
      exact zero_mem _
  refine prop_of_acyclic_filtration Q hQ h𝒜₁ hF hd hmono
    (fun p ↦ ⟨-p - 1, fun x hx hxF ↦ ((hmem hx).1 hxF).1 (by omega)⟩)
    (fun p ↦ ⟨1 - p, fun x hx ↦ (hmem hx).2 ⟨by omega, by omega⟩⟩)
    (fun n ↦ acyclic_ofSubmodule (hF n) (hd n) fun p x hx hxF hdx ↦ ?_) (fun n ↦ -(n + 1))
    fun n i h0 h1 x hx hxF ↦ ?_
  · rcases lt_trichotomy p (-n) with hp | rfl | hp
    · exact ⟨0, zero_mem _, by rw [((hmem hx).1 hxF).1 hp, map_zero]⟩
    · exact ⟨0, zero_mem _, by rw [hCz _ x (((hmem hx).1 hxF).2 rfl) hdx, map_zero]⟩
    · obtain ⟨y, hy, rfl⟩ := exists_mem_grading_differential_eq_of_acyclic hX hx hdx
      rcases eq_or_ne (p - 1) (-n) with hpn | hpn
      · -- In degree `-n` replace `y` by its component in the complement of the cycles.
        rw [hpn] at hy
        obtain ⟨c, hc, hcy⟩ := hCd _ y hy
        exact ⟨c, (hmem (hCk _ c hc)).2 ⟨by omega, fun _ ↦ hc⟩, hcy⟩
      · exact ⟨y, (hmem hy).2 ⟨by omega, by omega⟩, rfl⟩
  · exact (hmem hx).2 ⟨fun hi ↦ ((hmem hx).1 hxF).1 (by omega), fun hi ↦ absurd hi (by omega)⟩

end Filtration

section FiniteGlobalDimension

variable (n : ℕ)
  (hn : ∀ V : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece,
    HasProjectiveDimensionLT V n)
  (h𝒜 : (∀ p, 0 < p → 𝒜 p = ⊥) ∨
    ((∀ p, p < 0 → 𝒜 p = ⊥) ∧ IsSemisimpleRing (𝒜 0) ∧ 𝒜 1 = ⊥))
include hn h𝒜

/-- **Positselski's Theorem 7.8(b) (acyclic vs. absolutely acyclic).** At curvature zero, suppose
that every graded right module has projective dimension `< n`, and that the algebra vanishes either
in positive degrees, or in negative degrees and in degree one with semisimple degree zero part.
Then a module is acyclic if and only if it is absolutely acyclic. -/
theorem acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT :
    acyclic R h = absolutelyAcyclic R h := by
  refine le_antisymm ?_ (absolutelyAcyclic_le_acyclic R h)
  have := isClosedUnderColimitsOfShape_discrete_absolutelyAcyclic_of_hasProjectiveDimensionLT
    (R := R) (h := h) n hn (ULift.{u} ℕ)
  have := isClosedUnderLimitsOfShape_discrete_absolutelyAcyclic_of_hasProjectiveDimensionLT
    (R := R) (h := h) n hn (ULift.{u} ℕ)
  have hQ := totalizations_le_absolutelyAcyclic R h
  rcases h𝒜 with h𝒜 | ⟨h𝒜, _, h𝒜₁⟩
  · exact acyclic_le_of_forall_pos_eq_bot _ hQ h𝒜
  · exact acyclic_le_of_isSemisimpleRing _ hQ h𝒜 h𝒜₁

/-- **Positselski's Theorem 7.8(b) (acyclic vs. coacyclic).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, a module is acyclic if and only if it is
coacyclic. -/
theorem acyclic_eq_coacyclic_of_hasProjectiveDimensionLT : acyclic R h = coacyclic R h :=
  (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).trans
    (absolutelyAcyclic_eq_coacyclic_of_hasProjectiveDimensionLT n hn)

/-- **Positselski's Theorem 7.8(b) (acyclic vs. contraacyclic).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, a module is acyclic if and only if it is
contraacyclic. -/
theorem acyclic_eq_contraacyclic_of_hasProjectiveDimensionLT : acyclic R h = contraacyclic R h :=
  (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).trans
    (absolutelyAcyclic_eq_contraacyclic_of_hasProjectiveDimensionLT n hn)

/-- **Positselski's Theorem 7.8(b) (derived categories).** Under the hypotheses of
`acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT`, the comparison functor from the absolute
derived category to the derived category of the first kind is an equivalence. -/
theorem AbsoluteDerivedCategory.isEquivalence_toDerived_of_hasProjectiveDimensionLT :
    (AbsoluteDerivedCategory.toDerived R h).IsEquivalence :=
  (isEquivalence_toDerived_iff R h).2
    (acyclic_eq_absolutelyAcyclic_of_hasProjectiveDimensionLT n hn h𝒜).symm

end FiniteGlobalDimension

end TauCeti.CurvedDGRightModuleCat
