/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.KComplex
public import TauCeti.Algebra.Homology.ModuleCat.Grading
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Algebra.Module.GradedModule.DirectSum

/-!
# Internal grading of the K-complex

For a graded module with Hurwitz generators acting in degree `δ`, a coefficient of degree `p`
on a tuple of length `q` has internal degree `p + q • δ`. Each face trades one tuple entry for
one generator acting on the coefficient. Thus the differential preserves the internal degree,
which gives a grading on the homology of the K-complex. Taking `δ = 1` gives the usual grading
by number of branch points, either in natural or in integer degrees.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and
  the Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §4.1.
-/

public section

noncomputable section

namespace TauCeti.KComplex

variable {G Γ : Type*} [Group G] [DecidableEq Γ] (c : ConjClasses G)

section Terms

variable {k M : Type*} [Semiring k] [AddCommMonoid M] [Module k M]

variable [AddMonoid Γ] (𝓜 : InternalGrading k M Γ) (δ : Γ) in
/-- The internal grading on the term of the K-complex in chain degree `q`, with each tuple
entry contributing `δ` to the degree. -/
def grading (q : ℕ) : InternalGrading k ((Fin q → c.carrier) →₀ M) Γ := by
  classical
  exact ((InternalGrading.directSum (M := fun _ : Fin q → c.carrier ↦ M) (fun _ ↦ 𝓜)).map
    (finsuppLEquivDirectSum k M _).symm).coarsen (· + q • δ)

variable [AddMonoid Γ] (𝓜 : InternalGrading k M Γ) (δ : Γ) in
/-- A piece outside the image of the degree shift vanishes. In natural degrees with `δ = 1`
this includes every internal degree below the chain degree. -/
theorem grading_piece_eq_bot {q : ℕ} {n : Γ} (h : ∀ p, p + q • δ ≠ n) :
    (grading c 𝓜 δ q).piece n = ⊥ := by
  rw [grading, InternalGrading.coarsen_piece, eq_bot_iff, coarsenGrading_le_iff]
  exact fun p hp ↦ (h p hp).elim

variable [AddRightCancelMonoid Γ] (𝓜 : InternalGrading k M Γ) (δ : Γ)

/-- Membership in a shifted piece is tested on each coefficient. -/
@[simp]
theorem mem_grading_piece_add_iff {q : ℕ} {p : Γ} {x : (Fin q → c.carrier) →₀ M} :
    x ∈ (grading c 𝓜 δ q).piece (p + q • δ) ↔ ∀ w, x w ∈ 𝓜.piece p := by
  classical
  rw [grading, InternalGrading.coarsen_piece, coarsenGrading_apply_of_injective _
    (add_left_injective _), InternalGrading.mem_map_piece_iff]
  simp

end Terms

variable {c} {k M A : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  [AddRightCancelMonoid Γ] {𝓜 : InternalGrading k M Γ} {δ : Γ}
  [Semiring A] [Algebra k A] [Module A M] [IsScalarTower k A M]
  {r : c.carrier → A}
  (hr : ∀ (g : c.carrier) ⦃p⦄ ⦃x : M⦄, x ∈ 𝓜.piece p → r g • x ∈ 𝓜.piece (p + δ))

include hr in
/-- The K-differential preserves internal degree when the generators raise degree by `δ`. -/
theorem isHomogeneous_d (q : ℕ) :
    LinearMap.IsHomogeneous (d k M r q) (grading c 𝓜 δ (q + 1)).piece
      (grading c 𝓜 δ q).piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro n x hx
  rw [add_zero]
  by_cases hn : ∃ p, p + (q + 1) • δ = n
  · obtain ⟨p, rfl⟩ := hn
    rw [mem_grading_piece_add_iff] at hx
    rw [succ_nsmul', ← add_assoc, mem_grading_piece_add_iff]
    intro v
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, _root_.sum_apply]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [d_single, _root_.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_apply]
    apply zsmul_mem
    classical
    rw [Finsupp.single_apply]
    split
    · exact hr _ (hx w)
    · exact zero_mem _
  · rw [grading_piece_eq_bot c 𝓜 δ (not_exists.mp hn), Submodule.mem_bot] at hx
    simp [hx]

include hr in
/-- All differentials of the bundled chain complex preserve the internal grading. -/
theorem isHomogeneous_kComplex_d (h : IsHurwitzFamily r) (i j : ℕ) :
    LinearMap.IsHomogeneous ((kComplex k r h M).d i j).hom
      (grading c 𝓜 δ i).piece (grading c 𝓜 δ j).piece 0 := by
  by_cases hij : i = j + 1
  · subst i
    -- The exposed terms of kComplex are the tuple modules on which d acts.
    rw [kComplex_d]
    exact isHomogeneous_d hr j
  · rw [(kComplex k r h M).shape _ _ (fun e ↦ hij e.symm)]
    exact LinearMap.isHomogeneous_zero _ _ _

open HomologicalComplex

universe v

section Map

variable {V W : Type v} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {𝓥 : InternalGrading k V Γ} {𝓦 : InternalGrading k W Γ}
  (h : IsHurwitzFamily r) (f : V →ₗ[A] W) {p n : Γ}

/-- A coefficient map surjecting onto one piece induces a surjection onto the corresponding
shifted piece in each term of the K-complex. -/
theorem surjOn_kComplexMap_f (hs : Set.SurjOn f (𝓥.piece p) (𝓦.piece n)) (δ : Γ) (q : ℕ) :
    Set.SurjOn ((kComplexMap (k := k) (hr := h) f).f q)
      (SetLike.coe ((grading c 𝓥 δ q).piece (p + q • δ)))
      (SetLike.coe ((grading c 𝓦 δ q).piece (n + q • δ))) := by
  classical
  intro (x : (Fin q → c.carrier) →₀ W) hx
  have hx' := (mem_grading_piece_add_iff c 𝓦 δ).mp hx
  let F := Finsupp.mapRange.linearMap (α := Fin q → c.carrier) (f.restrictScalars k)
  have hmem : x ∈ ((grading c 𝓥 δ q).piece (p + q • δ)).map F := by
    rw [← Finsupp.sum_single x]
    refine Submodule.finsuppSum_mem k _ _ _ fun w _ ↦ ?_
    obtain ⟨y, hy, he⟩ := hs (hx' w)
    refine Submodule.mem_map.mpr ⟨Finsupp.single w y, ?_, ?_⟩
    · rw [mem_grading_piece_add_iff]
      intro v
      rw [Finsupp.single_apply]
      split
      · exact hy
      · exact zero_mem _
    · simp [F, he]
  rw [kComplexMap_f]
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hmem
  exact ⟨y, hy, he⟩

/-- Injectivity on a coefficient piece passes to the corresponding shifted chain group. -/
theorem injOn_kComplexMap_f (hi : Set.InjOn f (𝓥.piece p)) (δ : Γ) (q : ℕ) :
    Set.InjOn ((kComplexMap (k := k) (hr := h) f).f q)
      (SetLike.coe ((grading c 𝓥 δ q).piece (p + q • δ))) := by
  rw [kComplexMap_f]
  intro x hx y hy hxy
  -- By kComplexMap_f the map on tuple modules applies f to each coefficient.
  exact Finsupp.ext fun w ↦ hi ((mem_grading_piece_add_iff c 𝓥 δ).mp hx w)
    ((mem_grading_piece_add_iff c 𝓥 δ).mp hy w)
    (congrArg (fun t : (Fin q → c.carrier) →₀ W ↦ t w) hxy)

/-- A surjection in coefficient degree `p` lifts cycles if the map is injective one
generator degree higher. In chain degree zero there is no injectivity requirement. -/
theorem homologyGrading_piece_le_range_homologyMap_kComplexMap
    (hv : ∀ (g : c.carrier) ⦃i⦄ ⦃x : V⦄, x ∈ 𝓥.piece i → r g • x ∈ 𝓥.piece (i + δ))
    (hw : ∀ (g : c.carrier) ⦃i⦄ ⦃x : W⦄, x ∈ 𝓦.piece i → r g • x ∈ 𝓦.piece (i + δ))
    (q : ℕ) (hs : Set.SurjOn f (𝓥.piece p) (𝓦.piece n))
    (hi : q ≠ 0 → Set.InjOn f (𝓥.piece (p + δ))) :
    ((kComplex k r h W).homologyGrading (grading c 𝓦 δ) (isHomogeneous_kComplex_d hw h) q).piece
        (n + q • δ) ≤ LinearMap.range (homologyMap (kComplexMap (k := k) (hr := h) f) q).hom := by
  apply homologyGrading_piece_le_range_homologyMap _ _ _ _ _
    (surjOn_kComplexMap_f h f hs δ q)
  cases q with
  | zero =>
    rw [ChainComplex.next_nat_zero, (kComplex k r h V).shape 0 0 (by simp)]
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _
    -- Both elements are values of the zero differential out of degree zero.
    rfl
  | succ q =>
    rw [ChainComplex.next_nat_succ]
    refine (injOn_kComplexMap_f h f (hi (Nat.succ_ne_zero _)) δ q).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdx := (isHomogeneous_kComplex_d hv h (q + 1) q).map_mem hx
    rw [add_zero, succ_nsmul', ← add_assoc] at hdx
    exact hdx

end Map

end TauCeti.KComplex
