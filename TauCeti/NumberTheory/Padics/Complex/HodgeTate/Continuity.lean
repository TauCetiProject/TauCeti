/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Automatic continuity of representations admitting a Hodge–Tate frame

Let ρ be a representation of a monoid Γ on a finite free R-module T with basis e,
equipped with a homomorphism j : Γ →* Gal(PadicAlgCl p / ℚ_p) and a ring homomorphism
γ : R →+* ℂ_p. If ρ admits a column Hodge–Tate frame P of weights k in e
(PadicComplex.IsHodgeTateFrame), then along comap j (𝓝 1) the matrix of ρ g satisfies
((ρ g).toMatrix e e).map γ = P * diagonal (χ(j g) ^ (-k l)) * (j g • P⁻¹)
(PadicComplex.toMatrix_eq_of_isHodgeTateFrame). Continuity of the Galois action on ℂ_p and of
the cyclotomic twist implies ((ρ g).toMatrix e e).map γ → 1 along comap j (𝓝 1)
(PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame).

When γ is a topological embedding (Topology.IsInducing γ), as for ℚ_p → ℂ_p and ℤ_p → ℂ_p,
(ρ g).toMatrix e e → 1 in Matrix ι ι R (PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame).
For a topological group Γ with continuous j, multiplicativity propagates continuity from 1
to all of Γ (PadicComplex.continuous_toMatrix_of_isHodgeTateFrame), yielding joint continuity
of (g, v) ↦ ρ g v whenever e.equivFun is continuous
(PadicComplex.continuous_uncurry_of_isHodgeTateFrame), and unconditionally on finite-dimensional
normed ℚ_p-vector spaces (PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame).

## Main results

* PadicComplex.isHodgeTateFrame_of_comp_surjective: a Hodge–Tate frame for ρ'.comp j₁ descends
  along a surjective homomorphism j₁ to a Hodge–Tate frame for ρ'.
* PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame,
  PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame: convergence to 1 along comap j (𝓝 1).
* PadicComplex.continuous_toMatrix_of_isHodgeTateFrame,
  PadicComplex.continuous_uncurry_of_isHodgeTateFrame,
  PadicComplex.continuous_apply_of_isHodgeTateFrame: automatic continuity from a Hodge–Tate frame.
* PadicComplex.isInducing_algebraMap_ratPadic, PadicComplex.isInducing_padicIntToPadicComplex,
  PadicComplex.continuous_toMatrix_ratPadic_of_isHodgeTateFrame,
  PadicComplex.continuous_toMatrix_padicInt_of_isHodgeTateFrame,
  PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame: specializations to ℚ_p and
  ℤ_p.

## Provenance

Original formalization written directly in Tau Ceti's PadicComplex.IsHodgeTateFrame framework.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

section Descent

variable {p : ℕ} [Fact p.Prime] {Γ G R T ι : Type*} [Monoid Γ] [Monoid G] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [Fintype ι] [DecidableEq ι]

/-- If j₁ : Γ →* G is surjective and ρ'.comp j₁ admits a column Hodge–Tate frame along
j₂.comp j₁, then ρ' admits the same column Hodge–Tate frame along j₂. -/
theorem isHodgeTateFrame_of_comp_surjective {j₁ : Γ →* G} (hj₁ : Function.Surjective j₁)
    {j₂ : G →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ' : Representation R G T}
    {γ : R →+* ℂ_[p]} {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame (j₂.comp j₁) (ρ'.comp j₁) γ e P k) :
    IsHodgeTateFrame j₂ ρ' γ e P k := by
  obtain ⟨hP_unit, h_cols⟩ := (isHodgeTateFrame_iff e P k).mp hP
  refine (isHodgeTateFrame_iff e P k).mpr ⟨hP_unit, ?_⟩
  have hcomp : comap (j₂.comp j₁) (𝓝 1) = comap j₁ (comap j₂ (𝓝 1)) := by
    rw [MonoidHom.coe_comp, ← Filter.comap_comap]
  rw [hcomp, Filter.eventually_comap] at h_cols
  filter_upwards [h_cols] with y hy
  obtain ⟨g, rfl⟩ := hj₁ y
  exact hy g rfl

end Descent

section Tendsto

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If ρ admits a column Hodge–Tate frame P in a finite R-basis e, then
((ρ g).toMatrix e e).map γ tends to 1 in Matrix ι ι ℂ_[p] along comap j (𝓝 1). -/
theorem tendsto_toMatrix_map_of_isHodgeTateFrame {e : Basis ι R T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ ((ρ g).toMatrix e e).map γ) (comap j (𝓝 1)) (𝓝 1) := by
  obtain ⟨hP_unit, -⟩ := (isHodgeTateFrame_iff e P k).mp hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hlim : Tendsto (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) *
        P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] τ)) (𝓝 1) (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have hcont : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        (P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) *
          P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] τ)) a b) := by
      simp only [Matrix.mul_apply (M := P * Matrix.diagonal _), Matrix.mul_diagonal,
        Matrix.map_apply, MulSemiringAction.toRingHom_apply]
      refine continuous_finsetSum _ fun l _ ↦ ?_
      exact (continuous_const.mul (continuous_twist p (K := ℚ_[p]) (-k l))).mul
        (continuous_smul.comp (continuous_id.prodMk (continuous_const (y := P⁻¹ l b))))
    have h1 : (P * Matrix.diagonal (fun l ↦ twist (-k l)
        (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) *
        P⁻¹.map (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] 1)) a b =
        (1 : Matrix ι ι ℂ_[p]) a b := by
      have hdiag : Matrix.diagonal (fun l : ι ↦ twist (-k l)
          (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) = 1 := by
        ext r s
        have hone : (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv = 1 := rfl
        simp [Matrix.diagonal_apply, Matrix.one_apply, twist_def, hone]
      have hmap : P⁻¹.map
          (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] 1) = P⁻¹ := by
        ext r s
        simp [MulSemiringAction.toRingHom_apply, one_smul]
      rw [hdiag, hmap, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
    simpa only [h1] using (hcont.continuousAt (x := 1)).tendsto
  exact (hlim.comp tendsto_comap).congr'
    ((toMatrix_eq_of_isHodgeTateFrame hP).mono fun _ hg ↦ hg.symm)

/-- When γ : R →+* ℂ_[p] is a topological embedding (Topology.IsInducing), a column Hodge–Tate
frame forces (ρ g).toMatrix e e to tend to 1 in Matrix ι ι R along comap j (𝓝 1). -/
theorem tendsto_toMatrix_of_isHodgeTateFrame [TopologicalSpace R] (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (comap j (𝓝 1)) (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hγ.tendsto_nhds_iff.mpr ?_
  have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_toMatrix_map_of_isHodgeTateFrame hP) a) b
  simpa only [Function.comp_def, Matrix.map_apply, Matrix.one_apply, apply_ite γ, map_one,
    map_zero] using h1

end Tendsto

section Continuity

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
  [AddCommMonoid T] [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- **Automatic continuity of matrix entries from a Hodge–Tate frame.** If j is continuous,
γ : R →+* ℂ_[p] is a topological embedding, and ρ admits a column Hodge–Tate frame in a finite
R-basis e, then g ↦ (ρ g).toMatrix e e is continuous on Γ. -/
theorem continuous_toMatrix_of_isHodgeTateFrame (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) := by
  have h1 : Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (𝓝 1) (𝓝 1) :=
    (tendsto_toMatrix_of_isHodgeTateFrame hγ hP).mono_left <| by
      simpa only [map_one] using (hj.continuousAt (x := 1)).tendsto.le_comap
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt]
  have hshift : Tendsto (fun g : Γ ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).continuousAt (x := g₀) |>.tendsto
  have hmul : Tendsto (fun g : Γ ↦ (ρ g₀).toMatrix e e * (ρ (g₀⁻¹ * g)).toMatrix e e)
      (𝓝 g₀) (𝓝 ((ρ g₀).toMatrix e e * 1)) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun m _ ↦
      tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h1.comp hshift) m) b)
  have heq : (fun g : Γ ↦ (ρ g₀).toMatrix e e * (ρ (g₀⁻¹ * g)).toMatrix e e) =
      (fun g : Γ ↦ (ρ g).toMatrix e e) := by
    funext g
    rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel_left]
  simpa only [heq, Matrix.mul_one] using hmul

/-- **Joint automatic continuity of a representation from a Hodge–Tate frame.** Under the hypotheses
of continuous_toMatrix_of_isHodgeTateFrame, if T is a topological R-module with continuous
coordinate map e.equivFun, then (g, v) ↦ ρ g v is jointly continuous. -/
theorem continuous_uncurry_of_isHodgeTateFrame [TopologicalSpace T] [ContinuousAdd T]
    [ContinuousSMul R T] (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} (he : Continuous e.equivFun)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have hmat := continuous_toMatrix_of_isHodgeTateFrame hj hγ hP
  have hformula : (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) =
      fun x : Γ × T ↦ ∑ i : ι, (∑ l : ι, ((ρ x.fst).toMatrix e e) i l * e.equivFun x.snd l) •
        e i := by
    funext ⟨g, v⟩
    simp only [Function.uncurry_apply_pair]
    conv_lhs => rw [← e.sum_repr (ρ g v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simpa [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct] using
      (congrFun (LinearMap.toMatrix_mulVec_repr e e (ρ g) v) i).symm
  rw [hformula]
  refine continuous_finsetSum _ fun i _ ↦ Continuous.smul ?_ continuous_const
  refine continuous_finsetSum _ fun l _ ↦ Continuous.mul ?_ ?_
  · exact ((continuous_apply l).comp ((continuous_apply i).comp hmat)).comp continuous_fst
  · exact ((continuous_apply l).comp he).comp continuous_snd

/-- Pointwise automatic continuity of g ↦ ρ g v from a Hodge–Tate frame. -/
theorem continuous_apply_of_isHodgeTateFrame [TopologicalSpace T] [ContinuousAdd T]
    [ContinuousSMul R T] (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} (he : Continuous e.equivFun)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) (v : T) :
    Continuous (fun g : Γ ↦ ρ g v) :=
  (continuous_uncurry_of_isHodgeTateFrame hj hγ he hP).comp (continuous_id.prodMk continuous_const)

end Continuity

section PadicSpecializations

variable {p : ℕ} [Fact p.Prime]

/-- The canonical inclusion ℚ_[p] →+* ℂ_[p] is a topological embedding. -/
theorem isInducing_algebraMap_ratPadic : Topology.IsInducing (algebraMap ℚ_[p] ℂ_[p]) :=
  (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p])
    (norm_algebraMap' ℂ_[p])).isUniformInducing.isInducing

/-- The canonical inclusion ℤ_[p] →+* ℂ_[p] via ℚ_[p] is a topological embedding. -/
theorem isInducing_padicIntToPadicComplex :
    Topology.IsInducing ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) :=
  (AddMonoidHomClass.isometry_of_norm
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) fun x ↦ by
      rw [RingHom.comp_apply, norm_algebraMap', PadicInt.norm_def]; rfl)
    |>.isUniformInducing.isInducing

variable {Γ T ι : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Fintype ι] [DecidableEq ι] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Automatic continuity of matrix entries for a ℚ_[p]-representation admitting a Hodge–Tate
frame. -/
theorem continuous_toMatrix_ratPadic_of_isHodgeTateFrame [AddCommGroup T] [Module ℚ_[p] T]
    {ρ : Representation ℚ_[p] Γ T} (hj : Continuous j) {e : Basis ι ℚ_[p] T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ (algebraMap ℚ_[p] ℂ_[p]) e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) :=
  continuous_toMatrix_of_isHodgeTateFrame hj isInducing_algebraMap_ratPadic hP

/-- Automatic continuity of matrix entries for a ℤ_[p]-representation admitting a Hodge–Tate
frame. -/
theorem continuous_toMatrix_padicInt_of_isHodgeTateFrame [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T} (hj : Continuous j) {e : Basis ι ℤ_[p] T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) :=
  continuous_toMatrix_of_isHodgeTateFrame hj isInducing_padicIntToPadicComplex hP

/-- Joint automatic continuity of a representation on a finite-dimensional normed ℚ_[p]-vector
space admitting a Hodge–Tate frame. -/
theorem continuous_uncurry_ratPadic_of_isHodgeTateFrame [NormedAddCommGroup T] [NormedSpace ℚ_[p] T]
    {ρ : Representation ℚ_[p] Γ T} (hj : Continuous j) {e : Basis ι ℚ_[p] T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ (algebraMap ℚ_[p] ℂ_[p]) e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have : FiniteDimensional ℚ_[p] T := Module.Finite.of_basis e
  exact continuous_uncurry_of_isHodgeTateFrame hj isInducing_algebraMap_ratPadic
    e.equivFun.toLinearMap.continuous_of_finiteDimensional hP

end PadicSpecializations

end PadicComplex
