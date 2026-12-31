/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine independence of small and coned families, and affine interpolation

## Main results

* `AffineIndependent.eq_of_linearCombination_eq`: for an affinely independent family,
  `Finsupp.linearCombination` is injective on finitely supported weight families with the same
  total weight.
* `AffineIndependent.injOn_linearCombination`: the same for `Fintype.linearCombination`, on the
  weights of a given sum.
* `TauCeti.affineIndependent_iff_linearIndependent_vsub_vsub`: three points of an affine space
  are affinely independent iff the two vectors from the middle point to the outer points are
  linearly independent.
* `TauCeti.affineIndependent_fin_cons`: adding a point in front of a family keeps it affinely
  independent exactly when the point lies outside the affine span of the family. This is the
  affine form of Mathlib's `linearIndependent_fin_cons`; it shows that the cone on a simplex
  with an apex outside its affine span is again a simplex.
* `AffineIndependent.exists_affineMap_apply_eq`: arbitrary values at the points of an affinely
  independent family extend to an affine map.
* `AffineIndependent.exists_affineMap_apply_sum_smul_eq`: the weights of combinations of points of
  an affinely independent set, with a given total weight, are affine functions of the combination.
* `TauCeti.affineIndependent_iff_forall_exists_affineMap`: a family is affinely independent
  exactly when arbitrary scalar values at its points extend to an affine function.
* `TauCeti.affineInterpolationSubmodule k F s`: the functions that agree on `s` with an affine map.
  For scalar functions it is everything exactly when `s` is affinely independent
  (`TauCeti.affineInterpolationSubmodule_eq_top_iff`).
-/

public section

section LinearCombination

variable {k V ι : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- For an affinely independent family `p`, `Finsupp.linearCombination k p` is injective on
finitely supported weight families with the same total weight. -/
theorem AffineIndependent.eq_of_linearCombination_eq {p : ι → V} (hp : AffineIndependent k p)
    {w₁ w₂ : ι →₀ k} (hw : w₁.sum (fun _ c ↦ c) = w₂.sum (fun _ c ↦ c))
    (hpw : Finsupp.linearCombination k p w₁ = Finsupp.linearCombination k p w₂) : w₁ = w₂ := by
  have h0 : ∑ j ∈ (w₁ - w₂).support, (w₁ - w₂) j = 0 := by
    have : (w₁ - w₂).sum (fun _ c ↦ c) = 0 := by
      rw [Finsupp.sum_sub_index fun _ _ _ ↦ rfl, hw, sub_self]
    simpa [Finsupp.sum] using this
  have h1 : ∑ j ∈ (w₁ - w₂).support, (w₁ - w₂) j • p j = 0 := by
    have : Finsupp.linearCombination k p (w₁ - w₂) = 0 := by rw [map_sub, hpw, sub_self]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  ext i
  rw [← sub_eq_zero, ← sub_apply]
  by_cases hi : i ∈ (w₁ - w₂).support
  · exact hp.eq_zero_of_sum_eq_zero h0 h1 i hi
  · exact Finsupp.notMem_support_iff.1 hi

/-- For a finite affinely independent family `p`, `Fintype.linearCombination k p` is injective on
the weights of a given sum `a`. -/
theorem AffineIndependent.injOn_linearCombination [Fintype ι] {p : ι → V}
    (hp : AffineIndependent k p) (a : k) :
    Set.InjOn (Fintype.linearCombination k p) {w | ∑ i, w i = a} := by
  intro x hx y hy hxy
  exact funext fun i ↦ hp.eq_of_sum_eq_sum (s := Finset.univ) (hx.trans hy.symm) hxy i
    (Finset.mem_univ i)

end LinearCombination

namespace TauCeti

variable {k V P : Type*} [AddCommGroup V] [AddTorsor V P]

section Ring

variable [Ring k] [Module k V]

/-- Three points are affinely independent exactly when the two vectors from the middle point to
the outer points are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_vsub_vsub {x y z : P} :
    AffineIndependent k ![x, y, z] ↔ LinearIndependent k ![x -ᵥ y, z -ᵥ y] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (1 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (1 : Fin 3))]
  convert Iff.rfl using 2
  funext j
  fin_cases j <;> rfl

end Ring

section DivisionRing

variable [DivisionRing k] [Module k V]

/-- A family with a point added in front is affinely independent exactly when the family is
affinely independent and the new point lies outside its affine span. -/
theorem affineIndependent_fin_cons {n : ℕ} {q : P} {p : Fin n → P} :
    AffineIndependent k (Fin.cons q p : Fin (n + 1) → P) ↔
      AffineIndependent k p ∧ q ∉ affineSpan k (Set.range p) := by
  have himg : (Fin.cons q p : Fin (n + 1) → P) '' {j | j ≠ 0} = Set.range p := by
    ext y
    simp [Fin.exists_fin_succ]
  have hsub : AffineIndependent k (fun j : {j : Fin (n + 1) // j ≠ 0} =>
      (Fin.cons q p : Fin (n + 1) → P) j) ↔ AffineIndependent k p := by
    rw [← affineIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
    exact Iff.of_eq (congrArg _ (funext fun i => by simp [finSuccAboveEquiv_apply]))
  refine ⟨fun h => ⟨hsub.1 (h.comp_embedding (Function.Embedding.subtype _)), ?_⟩,
    fun ⟨hp, hq⟩ => (hsub.2 hp).affineIndependent_of_notMem_span (by rwa [himg])⟩
  have h0 := h.notMem_affineSpan_sdiff 0 Set.univ
  rwa [← Set.compl_eq_univ_sdiff, Set.compl_singleton_eq, himg, Fin.cons_zero] at h0

/-- Arbitrary values at the points of an affinely independent family extend to an affine map of
the ambient space. For a continuous extension see
`AffineIndependent.exists_continuousAffineMap_eqOn`. -/
theorem _root_.AffineIndependent.exists_affineMap_apply_eq {ι F : Type*} [AddCommGroup F]
    [Module k F] {p : ι → P} (hp : AffineIndependent k p) (f : ι → F) :
    ∃ A : P →ᵃ[k] F, ∀ i, A (p i) = f i := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨AffineMap.const k P 0, isEmptyElim⟩
  have hv := (affineIndependent_iff_linearIndependent_vsub k p i₀).1 hp
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((Module.Basis.span hv).constr ℕ fun i : {i // i ≠ i₀} => f i - f i₀)
  have hLv (i : ι) (hi : i ≠ i₀) : L (p i -ᵥ p i₀) = f i - f i₀ :=
    calc L (p i -ᵥ p i₀) = (L ∘ₗ Submodule.subtype _) (Module.Basis.span hv ⟨i, hi⟩) := by simp
      _ = f i - f i₀ := by rw [hL, Module.Basis.constr_basis]
  refine ⟨(AffineEquiv.vaddConst k (f i₀)).toAffineMap.comp
    (L.toAffineMap.comp (AffineEquiv.vaddConst k (p i₀)).symm.toAffineMap), fun i => ?_⟩
  by_cases hi : i = i₀
  · simp [hi]
  · simp [hLv i hi]

/-- A family of points is affinely independent exactly when arbitrary scalar values at its points
extend to an affine function on the ambient space. -/
theorem affineIndependent_iff_forall_exists_affineMap {ι : Type*} {p : ι → P} :
    AffineIndependent k p ↔ ∀ f : ι → k, ∃ A : P →ᵃ[k] k, ∀ i, A (p i) = f i := by
  classical
  refine ⟨fun hp f => hp.exists_affineMap_apply_eq f, fun h => ?_⟩
  -- Interpolate the coordinate functions; together they send `p i` to the basis vector `i`.
  choose A hA using fun j => h fun i => Pi.single (M := fun _ => k) i 1 j
  refine AffineIndependent.of_comp (AffineMap.pi A) ?_
  convert (Pi.linearIndependent_single_one ι k).affineIndependent using 1
  ext i j
  simp [hA]

end DivisionRing

section Weights

variable {k V ι : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [Fintype ι]

/-- For an affinely independent set `s`, the weights of a combination of points `w i ∈ s` with a
given total weight are affine functions of the combination. The points `w i` in `s` must be
distinct. -/
theorem _root_.AffineIndependent.exists_affineMap_apply_sum_smul_eq {s : Set V}
    (hs : AffineIndependent k ((↑) : s → V)) {w : ι → V} (hw : Set.InjOn w (w ⁻¹' s)) (c : k) :
    ∃ r : V →ᵃ[k] (ι → k), ∀ x : ι → k, ∑ i, x i = c → (∀ i, x i ≠ 0 → w i ∈ s) →
      r (∑ i, x i • w i) = x := by
  classical
  -- An affine map `A` with `A (w i) = Pi.single i 1` recovers weights of total `1`. For total `c`,
  -- replace its constant term `A 0` by `c • A 0`.
  let e : w ⁻¹' s ↪ s := ⟨s.restrictPreimage w, (Set.mapsTo_preimage w s).restrict_inj.2 hw⟩
  have he (i : w ⁻¹' s) : (e i : V) = w i := Set.restrictPreimage_coe s w i
  obtain ⟨A, hA⟩ := (hs.comp_embedding e).exists_affineMap_apply_eq
    fun i ↦ (Pi.single (i : ι) 1 : ι → k)
  have hAw (i : ι) (hi : w i ∈ s) : A (w i) = Pi.single i 1 := by
    simpa only [Function.comp_apply, he] using hA ⟨i, hi⟩
  refine ⟨A.linear.toAffineMap + AffineMap.const k V (c • A 0), fun x hxc hxs ↦ ?_⟩
  have hterm (i : ι) : x i • A.linear (w i) + x i • A 0 = Pi.single i (x i) := by
    by_cases hi : x i = 0
    · simp [hi]
    · rw [← smul_add, ← A.apply_eq_linear_add_apply_zero, hAw i (hxs i hi)]
      simp [← Pi.single_smul']
  calc A.linear (∑ i, x i • w i) + c • A 0
      = ∑ i, (x i • A.linear (w i) + x i • A 0) := by
        simp [Finset.sum_add_distrib, ← Finset.sum_smul, hxc]
    _ = x := by simp only [hterm, Finset.univ_sum_single]

end Weights

section InterpolationSubmodule

variable {V P : Type*} [AddCommGroup V] [AddTorsor V P]

/-- The functions `P → F` that agree on the set `s` with an affine map, as a submodule of all
functions: those whose restriction to `s` is the restriction of an affine map. -/
def affineInterpolationSubmodule (k F : Type*) [CommRing k] [Module k V] [AddCommGroup F]
    [Module k F] (s : Set P) : Submodule k (P → F) :=
  (LinearMap.funLeft k F ((↑) : s → P) ∘ₗ FunLike.coeLinearMap k (P →ᵃ[k] F)).range.comap
    (LinearMap.funLeft k F ((↑) : s → P))

/-- Membership in `affineInterpolationSubmodule`: some affine map agrees with the function on
`s`. -/
@[simp]
theorem mem_affineInterpolationSubmodule {k F : Type*} [CommRing k] [Module k V]
    [AddCommGroup F] [Module k F] {s : Set P} {f : P → F} :
    f ∈ affineInterpolationSubmodule k F s ↔ ∃ g : P →ᵃ[k] F, Set.EqOn g f s := by
  simp [affineInterpolationSubmodule, funext_iff, LinearMap.funLeft_apply, Set.EqOn]

/-- Every scalar function agrees on `s` with an affine function exactly when `s` is affinely
independent. -/
@[simp]
theorem affineInterpolationSubmodule_eq_top_iff {k : Type*} [Field k] [Module k V] {s : Set P} :
    affineInterpolationSubmodule k k s = ⊤ ↔ AffineIndependent k ((↑) : s → P) := by
  rw [affineIndependent_iff_forall_exists_affineMap, Submodule.eq_top_iff']
  simp only [mem_affineInterpolationSubmodule]
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨g, hg⟩ := h (Function.extend (↑) f 0)
    exact ⟨g, fun x => (hg x.property).trans (Subtype.val_injective.extend_apply f 0 x)⟩
  · obtain ⟨g, hg⟩ := h fun x => f x
    exact ⟨g, fun x hx => hg ⟨x, hx⟩⟩

end InterpolationSubmodule

end TauCeti
