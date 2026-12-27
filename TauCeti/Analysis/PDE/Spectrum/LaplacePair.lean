/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Analysis.PDE.Spectrum.MinMax
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# The compact form pair of the Dirichlet Laplacian

On a bounded open set `Ω` the value map `H¹₀(Ω) → L²(Ω)` is compact and injective with dense range,
and the Dirichlet integral `a(u, v) = ∫_Ω ∇u · ∇v` is a bounded symmetric form on `H¹₀(Ω)`. Together
they are a compact form pair (`TauCeti.CompactFormPair`), whose variational eigenvectors are the
eigenfunctions of `-Δ` with Dirichlet boundary values. This connects the abstract theory of Ritz
values and of eigenvalue approximation with the Dirichlet spectrum of `Ω`.

The pair is described by a predicate, `TauCeti.PDE.IsDirichletLaplacePair P`, so that results about
it need not carry the boundedness of `Ω` that its construction uses.

## Main declarations

* `TauCeti.PDE.IsDirichletLaplacePair`: `P` is the pair of the value map and the Dirichlet integral.
* `TauCeti.PDE.existsUnique_isDirichletLaplacePair`: on a bounded open set there is exactly one such
  pair.
* `TauCeti.PDE.IsDirichletLaplacePair.exists_pos_mul_norm_sq_le_energy`: its form is coercive on a
  bounded open set of positive dimension, by the Poincaré inequality.
* `TauCeti.PDE.IsDirichletLaplacePair.rayleighMinMax_top_eq_dirichletEigenvalue`: its min–max values
  are the Dirichlet eigenvalues of `-Δ` on `Ω`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, §7 and §10.
-/

public section

open Bornology MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

namespace PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- `P` is the compact form pair of the Dirichlet Laplacian on `Ω`: its form domain is `H¹₀(Ω)`, its
ambient space `L²(Ω)`, its inclusion the value map, and its form the Dirichlet integral
`a(u, v) = ∫_Ω ∇u · ∇v`. -/
structure IsDirichletLaplacePair
    (P : CompactFormPair ℝ (W1p0 mu Omega 2) (Lp ℝ 2 (mu.restrict (Omega : Set E)))) : Prop where
  /-- The inclusion is the value map. -/
  inclusion_apply : ∀ u, P.inclusion u = W1p.value (u : W1p mu Omega 2)
  /-- The form is the Dirichlet integral. -/
  form_apply : ∀ u v,
    P.form u v = ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ

/-- **The compact form pair of the Dirichlet Laplacian** exists and is unique on a bounded open
set. Its inclusion is compact by the Rellich–Kondrachov theorem. -/
theorem existsUnique_isDirichletLaplacePair (hOmega : IsBounded (Omega : Set E)) :
    ∃! P : CompactFormPair ℝ (W1p0 mu Omega 2) (Lp ℝ 2 (mu.restrict (Omega : Set E))),
      IsDirichletLaplacePair P := by
  let D := (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).comp
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
  have hD (u : W1p0 mu Omega 2) : D u = W1p.gradient (u : W1p mu Omega 2) := rfl
  refine ⟨{
    inclusion := W1p0.valueL
    injective := W1p0.valueL_injective
    denseRange := W1p0.denseRange_valueL_two
    isCompactOperator := W1p0.isCompactOperator_valueL (by norm_num) hOmega
    form := (innerSL ℝ).bilinearComp D D
    hermitian u v := by simp [real_inner_comm]
    exists_shifted_coercive := ⟨1, one_pos, 1, fun u ↦ ?_⟩ },
    ⟨fun u ↦ W1p0.valueL_apply u, fun u v ↦ rfl⟩, fun Q hQ ↦ ?_⟩
  · simp only [one_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      RCLike.re_to_real, real_inner_self_eq_norm_sq, hD, W1p0.valueL_apply]
    rw [add_comm, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Submodule.norm_coe]
  · ext u : 2
    · exact (hQ.inclusion_apply u).trans (W1p0.valueL_apply u).symm
    · ext v
      exact hQ.form_apply u v

namespace IsDirichletLaplacePair

variable {P : CompactFormPair ℝ (W1p0 mu Omega 2) (Lp ℝ 2 (mu.restrict (Omega : Set E)))}

/-- The energy of the pair is `‖∇u‖²`. -/
theorem energy_eq (hP : IsDirichletLaplacePair P) (u : W1p0 mu Omega 2) :
    P.energy u = ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 := by
  rw [CompactFormPair.energy_def, hP.form_apply, RCLike.re_to_real, real_inner_self_eq_norm_sq]

/-- The variational eigenspace of the pair at `lam` consists of the weak solutions `u ∈ H¹₀(Ω)` of
`-Δu = lam u`. -/
theorem mem_formEigenspace_iff (hP : IsDirichletLaplacePair P) {lam : ℝ} {u : W1p0 mu Omega 2} :
    u ∈ P.formEigenspace lam ↔ ∀ v : W1p0 mu Omega 2,
      ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
        lam * ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  simp only [CompactFormPair.mem_formEigenspace, hP.form_apply, hP.inclusion_apply,
    RCLike.ofReal_real_eq_id, id]

end IsDirichletLaplacePair

end General

namespace IsDirichletLaplacePair

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  {P : CompactFormPair ℝ (W1p0 volume Omega 2)
    (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}

/-- **Coercivity of the Dirichlet integral** on `H¹₀(Ω)`, for a bounded open set `Ω` of positive
dimension: `α ‖u‖² ≤ a(u, u)` for some `α > 0`, with the norm of `H¹(Ω)`. -/
theorem exists_pos_mul_norm_sq_le_energy (hP : IsDirichletLaplacePair P)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  refine ⟨((2 * R) ^ 2 + 1)⁻¹, by positivity, fun u ↦ ?_⟩
  rw [hP.energy_eq]
  simpa using W1p.mul_norm_sq_le_of_gradient_sub_value_bound (A := 1) (B := 0) (by norm_num)
    (by simp) (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.property)

/-- **The min–max values of the pair are the Dirichlet eigenvalues** of `-Δ` on a bounded open
set of positive dimension, counted with multiplicity. On the empty set both are `0` by convention,
since `H¹₀` has no subspace of positive dimension. -/
theorem rayleighMinMax_top_eq_dirichletEigenvalue (hP : IsDirichletLaplacePair P)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    P.rayleighMinMax ⊤ k = dirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 k := by
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · -- On the empty set `L²(Ω)`, hence `H¹₀(Ω)`, is trivial.
    have : Subsingleton (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :=
      ⟨fun f g ↦ Lp.ext (by simp [hempty, Filter.EventuallyEq])⟩
    have : Subsingleton (W1p0 volume Omega 2) := P.injective.subsingleton
    rw [CompactFormPair.rayleighMinMax_eq_zero fun W _ ↦ by
      simp [Module.finrank_zero_of_subsingleton], dirichletEigenvalue_def]
    refine (Eq.trans (congrArg sInf (Set.eq_empty_iff_forall_notMem.2 ?_)) Real.sInf_empty).symm
    rintro C ⟨W, hW, -⟩
    rw [Module.finrank_zero_of_subsingleton] at hW
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨hcoeff, hcoer⟩ := exists_isCoercive_laplacian_of_isBounded hOmega
  have hsymm (u v : W1p0 volume Omega 2) :=
    energyFormH1_one_zero_zero_comm (u : W1p volume Omega 2) (v : W1p volume Omega 2)
  obtain ⟨b, u, hb, heq⟩ :=
    exists_hilbertBasis_dirichletEigenvalue hcoeff hcoer hOmega hsymm hne
  refine (CompactFormPair.eigenvalue_eq_rayleighMinMax b
    (fun j ↦ (hP.inclusion_apply _).trans (hb j))
    (monotone_dirichletEigenvalue hcoeff hcoer hOmega hsymm hne) (fun j ↦ ?_) k).symm
  refine hP.mem_formEigenspace_iff.2 fun v ↦ ?_
  rw [← energyFormH1_one_zero_zero_eq_inner, heq]

end IsDirichletLaplacePair

end PDE

end TauCeti
