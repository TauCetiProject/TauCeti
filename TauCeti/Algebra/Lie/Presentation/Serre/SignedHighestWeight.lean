/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Lie.Presentation.Serre.HighestWeight
import TauCeti.Algebra.Lie.Presentation.Serre.Noetherian
import TauCeti.Algebra.Module.GradedModule.SignTwist
import TauCeti.RepresentationTheory.HighestWeightSystem.SignTwist

/-!
# Highest-weight vectors for the relations of a semisimple Lie algebra up to signs

Let `C` be a Cartan matrix of finite type and `K` a field of characteristic zero. Let `V` be a
finite-dimensional vector space graded by an abelian group `Q`, with operators `Eᵢ` and `Fᵢ` that
satisfy the relations between the Chevalley generators `eᵢ` and `fⱼ` up to signs `σᵢ`
(`TauCeti.IsSignedChevalleyAction`), for degrees `αᵢ` and additive maps `pᵢ : Q → ℤ` with
`pᵢ(αⱼ) = Cᵢⱼ`. Such operators arise from quantized enveloping algebras at parameters `vᵢ = ±1`.

If `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)`, the signs of the operators can be changed on each graded piece so that
they satisfy the relations of the semisimple Lie algebra of `C`. The Serre relations are automatic,
as `V` is finite-dimensional. So the comparison of highest-weight vectors of the same weight holds
as for `σᵢ = 1`.

## Main results

* `TauCeti.IsSignedChevalleyAction.lift_apply_eq_zero_iff`: a linear relation between the vectors
  `F_(i₁) ⋯ F_(iᵣ) m` that holds for one nonzero highest-weight vector `m` of degree `λ` holds for
  every other.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

open _root_.Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K Q V V' : Type*} [Field K] [AddCommGroup Q] [DecidableEq Q] [AddCommGroup V]
  [Module K V] [AddCommGroup V'] [Module K V'] {C : Matrix ι ι ℤ} {α : ι → Q} {p : ι → Q →+ ℤ}
  {σ : ι → ℤˣ} {G : InternalGrading K V Q} {G' : InternalGrading K V' Q} {E F : ι → End K V}
  {E' F' : ι → End K V'} {m : V} {m' : V'} {lam : Q}

/-! ### Removing the signs -/

/-- Operators that satisfy the relations between the Chevalley generators up to signs become part of
a Serre system when the signs of `Eᵢ` and `Fᵢ` are changed by `eᵢ(μ)` and `hᵢ(μ)` in degree `μ`, for
sign functions with the given products. The operators `Hᵢ` act by `pᵢ(μ)` in degree `μ`. -/
private theorem IsSignedChevalleyAction.exists_isSerreSystem [CharZero K] [FiniteDimensional K V]
    (hEF : IsSignedChevalleyAction α p σ G E F) (hC : ∀ i, C i i = 2)
    (hp : ∀ i j, p i (α j) = C i j) {e h : ι → Q → ℤˣ}
    (hne : ∀ i j μ, i ≠ j → h j μ * e i (μ + -α j) = e i μ * h j (μ + α i))
    (hhe : ∀ i μ, h i μ * e i (μ + -α i) = σ i ^ (p i μ - 1))
    (heh : ∀ i μ, e i μ * h i (μ + α i) = σ i ^ (p i μ - 1)) :
    ∃ H : ι → End K V, IsSerreSystem K C H (fun i => G.signTwist (e i) (E i))
      (fun i => G.signTwist (h i) (F i)) ∧ ∀ i μ, ∀ x ∈ G.piece μ, H i x = p i μ • x := by
  have hE (i μ x) (hx : x ∈ G.piece μ) := ((hEF.isHomogeneous_e i).signTwist (e i)).map_mem hx
  have hF (i μ x) (hx : x ∈ G.piece μ) := ((hEF.isHomogeneous_f i).signTwist (h i)).map_mem hx
  have hs (T : End K V) (s : ℤˣ) (x : V) : T (s • x) = s • T x := by
    simp only [Units.smul_def, map_zsmul]
  have h₁ (i j μ x) (hx : x ∈ G.piece μ) : G.signTwist (e i) (E i) (G.signTwist (h j) (F j) x) =
      (h j μ * e i (μ + -α j)) • E i (F j x) := by
    rw [G.signTwist_apply_of_mem _ _ (hF j μ x hx), G.signTwist_apply_of_mem _ _ hx, hs, smul_smul,
      mul_comm]
  have h₂ (i j μ x) (hx : x ∈ G.piece μ) : G.signTwist (h j) (F j) (G.signTwist (e i) (E i) x) =
      (e i μ * h j (μ + α i)) • F j (E i x) := by
    rw [G.signTwist_apply_of_mem _ _ (hE i μ x hx), G.signTwist_apply_of_mem _ _ hx, hs, smul_smul,
      mul_comm]
  have hlie {S T U : End K V} (hU : ∀ μ, ∀ x ∈ G.piece μ, S (T x) - T (S x) = U x) : ⁅S, T⁆ = U :=
    G.linearMap_ext fun μ x hx => by
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hU μ x hx]
  obtain ⟨H, hEFH, hH⟩ : ∃ H : ι → End K V,
      (∀ i, ⁅G.signTwist (e i) (E i), G.signTwist (h i) (F i)⁆ = H i) ∧
        ∀ i μ, ∀ x ∈ G.piece μ, H i x = p i μ • x := by
    refine ⟨_, fun i => rfl, fun i μ x hx => ?_⟩
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h₁ i i μ x hx,
      h₂ i i μ x hx, hhe, heh, ← smul_sub, hEF.e_f_self hx, smul_smul, Int.units_mul_self, one_smul]
  refine ⟨H, .of_isNoetherian hC (fun i j => hlie fun μ x hx => ?_) hEFH
    (fun i j hij => hlie fun μ x hx => ?_) (fun i j => hlie fun μ x hx => ?_)
    (fun i j => hlie fun μ x hx => ?_), hH⟩
  · rw [hH j μ x hx, hH i μ x hx, map_zsmul, map_zsmul, hH i μ x hx, hH j μ x hx, smul_comm,
      sub_self, LinearMap.zero_apply]
  · rw [h₁ i j μ x hx, h₂ i j μ x hx, hne i j μ hij, hEF.e_f_of_ne hij, sub_self,
      LinearMap.zero_apply]
  · rw [hH i _ _ (hE j μ x hx), hH i μ x hx, map_zsmul, ← sub_smul, map_add, hp,
      add_sub_cancel_left, LinearMap.smul_apply]
  · rw [hH i _ _ (hF j μ x hx), hH i μ x hx, map_zsmul, ← sub_smul, map_add, map_neg, hp,
      add_sub_cancel_left, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply]

omit [AddCommGroup Q] in
/-- One step of `exists_lift_eq_lift_signTwist`: if `a` acts on `m` through the `Fᵢ` as `y` does
through the operators with signs, and `a m` is homogeneous of degree `ν`, then `Fᵢ a` acts on `m` as
`± Fᵢ y` does through the operators with signs. -/
private theorem lift_ι_mul_apply_eq_lift_signTwist (h : ι → Q → ℤˣ) {a y : FreeAlgebra K ι} {ν : Q}
    (ha : FreeAlgebra.lift K F a m ∈ G.piece ν)
    (hy : FreeAlgebra.lift K F a m = FreeAlgebra.lift K (fun i => G.signTwist (h i) (F i)) y m)
    (i : ι) :
    FreeAlgebra.lift K F (FreeAlgebra.ι K i * a) m =
      FreeAlgebra.lift K (fun i => G.signTwist (h i) (F i)) (h i ν • (FreeAlgebra.ι K i * y))
        m := by
  rw [Units.smul_def, map_zsmul, map_mul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← hy,
    G.signTwist_apply_of_mem _ _ ha, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]

/-- For every noncommutative polynomial `x` there is a polynomial `y` such that `x` in the operators
`Fᵢ` acts on `m` as `y` in the operators with the signs `hᵢ` does. One `y` serves for two spaces
with vectors `m` and `m'` of the same degree. -/
private theorem exists_lift_eq_lift_signTwist (h : ι → Q → ℤˣ)
    (hF : ∀ i, LinearMap.IsHomogeneous (F i) G.piece G.piece (-α i))
    (hF' : ∀ i, LinearMap.IsHomogeneous (F' i) G'.piece G'.piece (-α i))
    (hm : m ∈ G.piece lam) (hm' : m' ∈ G'.piece lam) (x : FreeAlgebra K ι) :
    ∃ y : FreeAlgebra K ι,
      FreeAlgebra.lift K F x m = FreeAlgebra.lift K (fun i => G.signTwist (h i) (F i)) y m ∧
      FreeAlgebra.lift K F' x m' =
        FreeAlgebra.lift K (fun i => G'.signTwist (h i) (F' i)) y m' := by
  -- The polynomials that have the property and send `m` and `m'` to vectors of the same degree.
  let W : Set (FreeAlgebra K ι) := {a | ∃ ν y,
    (FreeAlgebra.lift K F a m ∈ G.piece ν ∧ FreeAlgebra.lift K F' a m' ∈ G'.piece ν) ∧
      FreeAlgebra.lift K F a m = FreeAlgebra.lift K (fun i => G.signTwist (h i) (F i)) y m ∧
      FreeAlgebra.lift K F' a m' = FreeAlgebra.lift K (fun i => G'.signTwist (h i) (F' i)) y m'}
  have hW (i : ι) : ∀ a ∈ W, FreeAlgebra.ι K i * a ∈ W := by
    rintro a ⟨ν, y, ⟨ha, ha'⟩, hy, hy'⟩
    refine ⟨ν + -α i, h i ν • (FreeAlgebra.ι K i * y), ⟨?_, ?_⟩,
      lift_ι_mul_apply_eq_lift_signTwist h ha hy i, lift_ι_mul_apply_eq_lift_signTwist h ha' hy' i⟩
    · rw [map_mul, mul_apply_eq_comp, FreeAlgebra.lift_ι_apply]
      exact (hF i).map_mem ha
    · rw [map_mul, mul_apply_eq_comp, FreeAlgebra.lift_ι_apply]
      exact (hF' i).map_mem ha'
  have hx : x ∈ Submodule.span K W := by
    induction x using FreeAlgebra.induction_ι_mul with
    | one => exact Submodule.subset_span ⟨lam, 1, by simpa using ⟨hm, hm'⟩, by simp, by simp⟩
    | smul r a ha => exact Submodule.smul_mem _ r ha
    | add a b ha hb => exact add_mem ha hb
    | ι_mul i a ha =>
      have hle : Submodule.span K W ≤
          (Submodule.span K W).comap (LinearMap.mulLeft K (FreeAlgebra.ι K i)) :=
        Submodule.span_le.2 fun b hb => Submodule.subset_span (hW i b hb)
      exact hle ha
  induction hx using Submodule.span_induction with
  | mem a ha => exact ha.elim fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, hy'⟩ := ha
    obtain ⟨z, hz, hz'⟩ := hb
    exact ⟨y + z, by simp [hy, hz], by simp [hy', hz']⟩
  | smul r a _ ha =>
    obtain ⟨y, hy, hy'⟩ := ha
    exact ⟨r • y, by simp [hy], by simp [hy']⟩

/-! ### Comparison of highest-weight vectors -/

/-- **The relations between lowering words on a highest-weight vector depend only on the weight,
also up to signs.** Let `C` be of finite type and `K` of characteristic zero, let `pᵢ(αⱼ) = Cᵢⱼ`,
and let the signs satisfy `σᵢ^(Cᵢⱼ) = σⱼ^(Cⱼᵢ)`. On two finite-dimensional graded spaces let `Eᵢ`,
`Fᵢ` and `E'ᵢ`, `F'ᵢ` satisfy the relations between the Chevalley generators up to the signs `σᵢ`.
Let `m` and `m'` be nonzero vectors of the same degree `λ` that are killed by the `Eᵢ` and the
`E'ᵢ`. A noncommutative polynomial in the `Fᵢ` kills `m` if and only if the same polynomial in the
`F'ᵢ` kills `m'`. For Serre systems this is `IsSerreSystem.lift_apply_eq_zero_iff`. -/
theorem IsSignedChevalleyAction.lift_apply_eq_zero_iff [Fintype ι] [DecidableEq ι] [CharZero K]
    [FiniteDimensional K V] [FiniteDimensional K V'] (hEF : IsSignedChevalleyAction α p σ G E F)
    (hEF' : IsSignedChevalleyAction α p σ G' E' F') (hC : C.IsFiniteCartan)
    (hp : ∀ i j, p i (α j) = C i j) (hσ : ∀ i j, σ i ^ C i j = σ j ^ C j i) (hm : m ∈ G.piece lam)
    (hm0 : m ≠ 0) (hEm : ∀ i, E i m = 0) (hm' : m' ∈ G'.piece lam) (hm0' : m' ≠ 0)
    (hEm' : ∀ i, E' i m' = 0) (x : FreeAlgebra K ι) :
    FreeAlgebra.lift K F x m = 0 ↔ FreeAlgebra.lift K F' x m' = 0 := by
  -- The `αᵢ` are linearly independent, as `C` is nondegenerate.
  have hα : LinearIndependent ℤ α := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun (hC.mulVec_eq_zero_iff.1 (funext fun i => by
      simpa [hp, Matrix.mulVec, dotProduct, mul_comm] using congrArg (p i) hc))
  obtain ⟨e, h, θ, hθ, he, hh, heh⟩ := hα.exists_signs_mul_eq_zpow (σ := σ) (p := p)
    (fun i => by rw [hp, hC.diag, zpow_ofNat, Int.units_sq]) (fun i j => by rw [hp, hp, hσ])
  have he' (i j : ι) (μ : Q) : e i (μ + -α j) = e i μ * θ i j := by
    rw [← neg_one_zsmul, he, zpow_neg_one, Int.units_inv_eq_self]
  have hh' (i j : ι) (μ : Q) : h j (μ + α i) = h j μ * θ i j := by
    simpa using hh j i μ 1
  have hne (i j : ι) (μ : Q) (_ : i ≠ j) : h j μ * e i (μ + -α j) = e i μ * h j (μ + α i) := by
    rw [he', hh', mul_left_comm]
  have h₁ (i : ι) (μ : Q) : h i μ * e i (μ + -α i) = σ i ^ (p i μ - 1) := by
    rw [he', hθ, mul_one, mul_comm, heh]
  have h₂ (i : ι) (μ : Q) : e i μ * h i (μ + α i) = σ i ^ (p i μ - 1) := by
    rw [hh', hθ, mul_one, heh]
  obtain ⟨H, hS, hH⟩ := hEF.exists_isSerreSystem hC.diag hp hne h₁ h₂
  obtain ⟨H', hS', hH'⟩ := hEF'.exists_isSerreSystem hC.diag hp hne h₁ h₂
  obtain ⟨y, hy, hy'⟩ :=
    exists_lift_eq_lift_signTwist h hEF.isHomogeneous_f hEF'.isHomogeneous_f hm hm' x
  rw [hy, hy']
  exact hS.lift_apply_eq_zero_iff hS' hC (c := fun i => (p i lam : K)) hm0
    (fun i => by rw [hH i lam m hm, Int.cast_smul_eq_zsmul])
    (fun i => by rw [G.signTwist_apply_of_mem _ _ hm, hEm, smul_zero]) hm0'
    (fun i => by rw [hH' i lam m' hm', Int.cast_smul_eq_zsmul])
    (fun i => by rw [G'.signTwist_apply_of_mem _ _ hm', hEm', smul_zero]) y

end TauCeti
