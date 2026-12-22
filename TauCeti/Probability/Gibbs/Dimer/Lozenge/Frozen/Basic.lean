/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.RowCode
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
public import TauCeti.Dynamics.Ergodic.Action.TimeMap

/-!
# Measures on frozen tilings are lozenge Gibbs

A frozen tiling (`TauCeti.IsFrozenTiling`) is equal to every plane tiling differing from it on
finitely many edges, so its completion sets are singletons. Hence every measure carried by frozen
tilings satisfies the cylinder identities of `TauCeti.IsLozengeGibbs`
(`TauCeti.measure_cylinder_eq_of_ae_isFrozenTiling`): if a frozen tiling `η` agrees with a plane
tiling `ω` on a window `E` around the finite set `F` where `ω` and `ω'` differ, then replacing `η`
by `ω'` on `F` gives a plane tiling at finite distance from `η`, hence `η` itself, so `η` agrees
with `ω'` on `E`. A probability measure carried by frozen tilings is therefore lozenge Gibbs
(`TauCeti.isLozengeGibbs_of_ae_isFrozenTiling`).

In particular every probability measure carried by the plane tilings `Φ₂` with no lozenge of type
2 is lozenge Gibbs (`TauCeti.isLozengeGibbs_of_ae_mem_typeTwoFreeTilings`), and the point masses at
the three frozen tilings by a single type of lozenge are lozenge Gibbs
(`TauCeti.isLozengeGibbs_dirac_decide_k_eq`). These three tilings are fixed by every translation
(`TauCeti.vadd_decide_k_eq`), so their point masses are invariant lozenge Gibbs measures
(`TauCeti.dirac_decide_k_eq_mem_lozengeGibbsInvariant`), ergodic
(`TauCeti.ergodicVAdd_dirac_decide_k_eq`) and hence extreme points of `𝒢_inv`
(`TauCeti.dirac_decide_k_eq_mem_extremePoints_lozengeGibbsInvariant`).

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Exercises 13.3 and 13.9.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- If a frozen tiling `η` agrees with a plane tiling `ω` on a window `E` containing every edge of
every face that contains an edge of `F`, and the plane tiling `ω'` agrees with `ω` off `F`, then
`η` agrees with `ω'` on `E`. -/
theorem IsFrozenTiling.forall_mem_eq_of_forall_mem_eq {η ω ω' : TriEdge → Bool}
    (hη : IsFrozenTiling η) (hω' : IsTiling univ {e | ω' e = true}) {F E : Finset TriEdge}
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    (hηω : ∀ e ∈ E, η e = ω e) : ∀ e ∈ E, η e = ω' e := by
  classical
  -- Replace `η` by `ω'` on `F`.
  let η' : TriEdge → Bool := fun e => if e ∈ F then ω' e else η e
  have hη' : IsTiling univ {e | η' e = true} := by
    have hηt := isTiling_univ_iff.1 hη.isTiling
    rw [isTiling_univ_iff] at hω' ⊢
    intro f
    by_cases hf : ∃ e ∈ F, e ∈ f.edges
    · -- On a face meeting `F`, `η'` agrees with `ω'`.
      obtain ⟨e₀, he₀F, he₀f⟩ := hf
      refine (existsUnique_congr fun e => ?_).2 (hω' f)
      refine and_congr_left fun hef => ?_
      have hEe := hE e₀ he₀F f e he₀f hef
      simp only [mem_ofPred_eq, η']
      split_ifs with heF
      · rfl
      · rw [hηω e hEe, hF e heF]
    · -- On the other faces, `η'` agrees with `η`.
      refine (existsUnique_congr fun e => ?_).2 (hηt f)
      refine and_congr_left fun hef => ?_
      have heF : e ∉ F := fun heF => hf ⟨e, heF, hef⟩
      simp only [mem_ofPred_eq, η', heF, ite_false]
  have hfin : {e | η e ≠ η' e}.Finite :=
    F.finite_toSet.subset fun e he => by
      by_contra heF
      have heF' : e ∉ F := by simpa using heF
      exact he (by simp [η', heF'])
  have heq := hη.eq_of_finite η' hη' hfin
  intro e he
  by_cases heF : e ∈ F
  · rw [← heq]
    simp [η', heF]
  · rw [hηω e he, hF e heF]

/-- **Cylinder identities for frozen tilings.** A measure carried by frozen tilings gives equal
mass to the cylinders on `E` of plane tilings `ω`, `ω'` agreeing off `F`, for every window `E`
containing every edge of every face that contains an edge of `F`. -/
theorem measure_cylinder_eq_of_ae_isFrozenTiling {μ : Measure (TriEdge → Bool)}
    (hμ : ∀ᵐ η ∂μ, IsFrozenTiling η) {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    μ {η | ∀ e ∈ E, η e = ω e} = μ {η | ∀ e ∈ E, η e = ω' e} := by
  refine measure_congr ?_
  filter_upwards [hμ] with η hη
  exact ⟨hη.forall_mem_eq_of_forall_mem_eq hω' hF hE,
    hη.forall_mem_eq_of_forall_mem_eq hω (fun e he => (hF e he).symm) hE⟩

/-- **Probability measures on frozen tilings are lozenge Gibbs.** -/
theorem isLozengeGibbs_of_ae_isFrozenTiling {μ : Measure (TriEdge → Bool)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ η ∂μ, IsFrozenTiling η) : IsLozengeGibbs μ :=
  isLozengeGibbs_iff.2 ⟨inferInstance, ae_iff.1 (hμ.mono fun _ h => h.isTiling),
    fun _ _ _ _ hω hω' hF hE => measure_cylinder_eq_of_ae_isFrozenTiling hμ hω hω' hF hE⟩

/-- **Probability measures on `Φ₂` are lozenge Gibbs**: every probability measure carried by the
plane tilings with no lozenge of type 2 is lozenge Gibbs. -/
theorem isLozengeGibbs_of_ae_mem_typeTwoFreeTilings {μ : Measure (TriEdge → Bool)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ η ∂μ, η ∈ typeTwoFreeTilings) : IsLozengeGibbs μ :=
  isLozengeGibbs_of_ae_isFrozenTiling (hμ.mono fun _ => isFrozenTiling_of_mem_typeTwoFreeTilings)

/-- The point mass at a frozen tiling is lozenge Gibbs. -/
theorem IsFrozenTiling.isLozengeGibbs_dirac {η : TriEdge → Bool} (hη : IsFrozenTiling η) :
    IsLozengeGibbs (Measure.dirac η) :=
  isLozengeGibbs_of_ae_isFrozenTiling (by rw [ae_dirac_eq]; exact hη)

/-- The point masses at the three tilings by a single type of lozenge are lozenge Gibbs. -/
theorem isLozengeGibbs_dirac_decide_k_eq (k : Fin 3) :
    IsLozengeGibbs (Measure.dirac fun e : TriEdge => decide (e.k = k)) :=
  (isFrozenTiling_decide_k_eq k).isLozengeGibbs_dirac

/-- The frozen tilings are fixed by every translation. -/
@[simp] theorem vadd_decide_k_eq (w : ℤ × ℤ) (k : Fin 3) :
    (w +ᵥ fun e : TriEdge => decide (e.k = k)) = fun e => decide (e.k = k) := by
  funext e
  simp

/-- A frozen tiling is the only configuration whose translate by `w` is that frozen tiling. -/
@[simp] theorem preimage_vadd_singleton_decide_k_eq (w : ℤ × ℤ) (k : Fin 3) :
    (w +ᵥ ·) ⁻¹' {fun e : TriEdge => decide (e.k = k)} = {fun e : TriEdge => decide (e.k = k)} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff]
  conv_lhs => rw [← vadd_decide_k_eq w k]
  exact vadd_left_cancel_iff w

/-- The point mass at a frozen tiling is translation-invariant. -/
instance instVAddInvariantMeasureDiracDecideKEq (k : Fin 3) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool)
      (Measure.dirac fun e : TriEdge => decide (e.k = k)) :=
  vaddInvariantMeasure_dirac_of_forall_vadd_eq fun w => vadd_decide_k_eq w k

/-- The point masses at the frozen tilings are invariant lozenge Gibbs measures. -/
theorem dirac_decide_k_eq_mem_lozengeGibbsInvariant (k : Fin 3) :
    Measure.dirac (fun e : TriEdge => decide (e.k = k)) ∈ lozengeGibbsInvariant :=
  mem_lozengeGibbsInvariant_iff.2 ⟨isLozengeGibbs_dirac_decide_k_eq k, inferInstance⟩

/-- The point masses at the frozen tilings are ergodic. -/
theorem ergodicVAdd_dirac_decide_k_eq (k : Fin 3) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) (Measure.dirac fun e : TriEdge => decide (e.k = k)) :=
  ergodicVAdd_dirac _

/-- The point masses at the frozen tilings are extreme points of `𝒢_inv`. -/
theorem dirac_decide_k_eq_mem_extremePoints_lozengeGibbsInvariant (k : Fin 3) :
    Measure.dirac (fun e : TriEdge => decide (e.k = k)) ∈
      extremePoints ℝ≥0∞ lozengeGibbsInvariant :=
  (mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd
    (dirac_decide_k_eq_mem_lozengeGibbsInvariant k)).2 (ergodicVAdd_dirac_decide_k_eq k)

end TauCeti
