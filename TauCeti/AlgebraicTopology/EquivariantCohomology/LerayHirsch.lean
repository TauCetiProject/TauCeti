/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Bases of equivariant cohomology from the Leray–Hirsch theorem

Let a topological group `G` act continuously on a space `X`, and suppose that the classifying space
`BG` has no odd cohomology over `k`, as is the case for a torus. Let `e d i` be homogeneous classes
of the Borel construction `EG ×_G X`, of degree `d`. The Leray–Hirsch theorem for
`π : EG ×_G X → BG`, when it applies, says that in every degree `m` the map

`⨁_{d + q = m} ⨁_i H^q(BG; k) ⟶ Hᵐ(EG ×_G X; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,

is bijective (`TopCat.lerayHirsch`). This file assembles these statements, one for each degree, into
one about modules: the classes `e d i` are a basis of the equivariant cohomology `H_G^*(X; k)` over
the cohomology ring of `BG`.

The equivariant cohomology is an algebra over the even cohomology ring
`TauCeti.EvenClassifyingCohomology G k`, which is commutative. It is the whole cohomology ring of
`BG` when the odd cohomology vanishes, and without that assumption the classes `e d i` generate a
smaller module over it.

## Main definitions

* `TauCeti.EquivariantCohomology.basisOfLerayHirsch`: the basis given by the classes `e d i`.

## Main results

* `TauCeti.EquivariantCohomology.of_smul_equivBorel_symm_of`: the action of a homogeneous class of
  `BG` on a homogeneous class of `EG ×_G X` is the cup product with its pullback.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4D.1.
-/

public section

noncomputable section

open Bundle CategoryTheory DirectSum Limits Module MonoidalCategory TauCeti.AssociatedBundle

universe u v

namespace TauCeti.EquivariantCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {k : Type u} [CommRing k] {κ : ℕ → Type v} [∀ d, DecidableEq (κ d)]
  (e : ∀ d, κ d → (TopCat.of (BorelConstruction G X)).singularCohomology
    (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d)

/-- The product of a homogeneous class of `BG` with a homogeneous class of the Borel construction is
the cup product with the pullback along `EG ×_G X → BG`. -/
theorem of_smul_equivBorel_symm_of {i d : ℕ}
    (a : (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i))
    (y : (TopCat.of (BorelConstruction G X)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d) :
    (DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
        (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i) : Type u)) i a :
        EvenClassifyingCohomology G k) • (equivBorel G X k).symm (DirectSum.of _ d y) =
      (equivBorel G X k).symm (DirectSum.of _ (2 * i + d)
        ((TopCat.of (BorelConstruction G X)).singularCup k (λ_ _).inv (λ_ _).hom (2 * i) d
          (2 * i + d) rfl
          (TopCat.singularCohomologyMap (projHom G (MilnorBundleFiber G) X) (2 * i) a) y)) := by
  refine (equivBorel G X k).injective ?_
  rw [Algebra.smul_def, map_mul, equivBorel_algebraMap, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, TopCat.evenSingularCohomologyInclusion_of,
    TopCat.singularCohomologyAlgHom_of, TopCat.of_mul_of_singularCohomology]

/-- The source of the Leray–Hirsch map in degree `m`. -/
private abbrev Source (G : Type u) [Group G] [TopologicalSpace G] (k : Type u) [CommRing k]
    (κ : ℕ → Type v) (m : ℕ) :=
  ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, κ pq.val.1,
    (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) j.1.val.2

variable (G k κ) in
/-- The part of total degree `m` of a family of coefficients in the even cohomology ring of `BG`, as
an element of the source of the Leray–Hirsch map. -/
private def sourcePart (m : ℕ) :
    ((Σ d, κ d) →₀ EvenClassifyingCohomology G k) →ₗ[k] Source G k κ m :=
  Finsupp.lsum k fun j ↦ DirectSum.toModule k ℕ _ fun i ↦
    if h : j.1 + 2 * i = m then
      DirectSum.lof k _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, κ pq.val.1 ↦
        (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
          (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) j.1.val.2) ⟨⟨(j.1, 2 * i), h⟩, j.2⟩
    else 0

omit [IsTopologicalGroup G] in
private theorem sourcePart_single_of (m d i : ℕ) (r : κ d)
    (a : (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i)) :
    sourcePart G k κ m (Finsupp.single ⟨d, r⟩ (DirectSum.of _ i a)) =
      if h : d + 2 * i = m then
        DirectSum.lof k _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, κ pq.val.1 ↦
          (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
            (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) j.1.val.2) ⟨⟨(d, 2 * i), h⟩, r⟩ a
      else 0 := by
  rw [sourcePart, Finsupp.lsum_single, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  split_ifs <;> rfl

omit [IsTopologicalGroup G] in
/-- The coefficients can be read off their parts of every total degree. -/
private theorem sourcePart_apply (x : (Σ d, κ d) →₀ EvenClassifyingCohomology G k) (d i : ℕ)
    (r : κ d) : sourcePart G k κ (d + 2 * i) x ⟨⟨(d, 2 * i), rfl⟩, r⟩ = x ⟨d, r⟩ i := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, _root_.add_apply,
      DirectSum.add_apply]
  | single j c =>
    obtain ⟨d', r'⟩ := j
    induction c using DirectSum.induction_on with
    | zero => simp
    | add c c' hc hc' => rw [Finsupp.single_add, map_add, DirectSum.add_apply, hc, hc',
        _root_.add_apply, DirectSum.add_apply]
    | of i' a =>
      rw [sourcePart_single_of]
      by_cases hj : (⟨d', r'⟩ : Σ d, κ d) = ⟨d, r⟩
      · obtain ⟨rfl, hr⟩ := Sigma.mk.inj_iff.1 hj
        obtain rfl := eq_of_heq hr
        rw [Finsupp.single_eq_same]
        by_cases hi : i' = i
        · subst hi
          rw [dite_eq_left rfl, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [dite_eq_right (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi),
            DirectSum.zero_apply]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hj), DirectSum.zero_apply]
        split_ifs with h
        · rw [DirectSum.lof_eq_of]
          refine DirectSum.of_eq_of_ne _ _ _ fun he ↦ hj ?_
          exact (congrArg (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = d + 2 * i}, κ pq.val.1 ↦
            (⟨j.1.val.1, j.2⟩ : Σ d, κ d)) he).symm
        · rw [DirectSum.zero_apply]

/-- The combination of the classes `e` with coefficients in the even cohomology ring of `BG` is
computed in every degree by the Leray–Hirsch map. -/
private theorem equivBorel_linearCombination_apply
    (x : (Σ d, κ d) →₀ EvenClassifyingCohomology G k) (m : ℕ) :
    equivBorel G X k (Finsupp.linearCombination (EvenClassifyingCohomology G k)
        (fun j : Σ d, κ d ↦ (equivBorel G X k).symm (DirectSum.of _ j.1 (e j.1 j.2))) x) m =
      TopCat.lerayHirsch (projHom G (MilnorBundleFiber G) X) m e (sourcePart G k κ m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
  | single j c =>
    obtain ⟨d, r⟩ := j
    rw [Finsupp.linearCombination_single]
    induction c using DirectSum.induction_on with
    | zero => simp
    | add c c' hc hc' => simp only [add_smul, Finsupp.single_add, map_add, DirectSum.add_apply,
        hc, hc']
    | of i a =>
      rw [of_smul_equivBorel_symm_of, AlgEquiv.apply_symm_apply, sourcePart_single_of]
      split_ifs with h
      · subst h
        rw [TopCat.lerayHirsch_lof, TopCat.of_singularCup,
          ← TopCat.of_singularCup _ (add_comm (2 * i) d), DirectSum.of_eq_same]
      · rw [map_zero, DirectSum.of_eq_of_ne _ _ _ fun hm ↦ h (by rw [hm]; exact add_comm _ _)]

/-- If `BG` has no odd cohomology, the image of every homogeneous element of the source of the
Leray–Hirsch map is a multiple of one of the classes `e` by a class of even degree of `BG`. -/
private theorem equivBorel_symm_lerayHirsch_of_mem_span
    (hBG : ∀ n, Odd n → IsZero ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n))
    {m : ℕ} (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, κ pq.val.1)
    (a : (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) j.1.val.2) :
    (equivBorel G X k).symm (DirectSum.of _ m (TopCat.lerayHirsch
        (projHom G (MilnorBundleFiber G) X) m e (DirectSum.lof k _ _ j a))) ∈
      Submodule.span (EvenClassifyingCohomology G k) (Set.range fun j : Σ d, κ d ↦
        (equivBorel G X k).symm (DirectSum.of _ j.1 (e j.1 j.2))) := by
  obtain ⟨⟨⟨d, q⟩, h⟩, r⟩ := j
  rw [TopCat.lerayHirsch_lof, TopCat.of_singularCup]
  rcases Nat.even_or_odd' q with ⟨i, rfl | rfl⟩
  · have h := of_smul_equivBorel_symm_of a (e d r)
    rw [TopCat.of_singularCup] at h
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, r⟩, rfl⟩)
  · have := ModuleCat.subsingleton_of_isZero (hBG _ (odd_two_mul_add_one i))
    rw [Subsingleton.elim a 0]
    simp

/-- **The Leray–Hirsch basis of equivariant cohomology.** Suppose that `BG` has no odd cohomology
over `k`, and that homogeneous classes `e d i` of `EG ×_G X` of degree `d` satisfy the conclusion of
the Leray–Hirsch theorem for `EG ×_G X → BG` in every degree. Then they form a basis of
`H_G^*(X; k)` over the even cohomology ring of `BG`. -/
def basisOfLerayHirsch
    (hBG : ∀ n, Odd n → IsZero ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n))
    (he : ∀ n, Function.Bijective
      (TopCat.lerayHirsch (projHom G (MilnorBundleFiber G) X) n e)) :
    Basis (Σ d, κ d) (EvenClassifyingCohomology G k) (EquivariantCohomology G X k) :=
  .mk (v := fun j ↦ (equivBorel G X k).symm (DirectSum.of _ j.1 (e j.1 j.2)))
    (by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      refine Finsupp.ext fun ⟨d, r⟩ ↦ DirectSum.ext fun i ↦ ?_
      have h := equivBorel_linearCombination_apply e x (d + 2 * i)
      rw [hx, map_zero, DirectSum.zero_apply] at h
      rw [← sourcePart_apply, (he _).1 (h.symm.trans (map_zero _).symm), DirectSum.zero_apply,
        _root_.zero_apply, DirectSum.zero_apply])
    (by
      intro y _
      rw [← (equivBorel G X k).symm_apply_apply y]
      induction equivBorel G X k y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
      | of m y =>
        obtain ⟨g, rfl⟩ := (he m).2 y
        induction g using DirectSum.induction_on with
        | zero => simp only [map_zero, zero_mem]
        | add g g' hg hg' => simp only [map_add]; exact add_mem hg hg'
        | of j a => exact equivBorel_symm_lerayHirsch_of_mem_span e hBG j a)

/-- The vectors of the Leray–Hirsch basis are the given classes. -/
@[simp]
theorem basisOfLerayHirsch_apply
    (hBG : ∀ n, Odd n → IsZero ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n))
    (he : ∀ n, Function.Bijective
      (TopCat.lerayHirsch (projHom G (MilnorBundleFiber G) X) n e)) (j : Σ d, κ d) :
    basisOfLerayHirsch e hBG he j = (equivBorel G X k).symm (DirectSum.of _ j.1 (e j.1 j.2)) :=
  Basis.mk_apply _ _ j

end TauCeti.EquivariantCohomology
