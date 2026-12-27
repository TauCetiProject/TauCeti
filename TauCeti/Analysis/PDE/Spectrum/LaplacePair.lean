/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.Analysis.PDE.Spectrum.MinMax
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Kernel
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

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
* `TauCeti.PDE.IsDirichletLaplacePair.exists_pos_mul_norm_sq_le_energy`: its form is coercive in
  positive dimension, a Poincaré inequality.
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
  have hD (u : W1p0 mu Omega 2) : D u = W1p.gradient (u : W1p mu Omega 2) := by simp [D]
  have hform (u v : W1p0 mu Omega 2) : (innerSL ℝ).bilinearComp D D u v =
      ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
    rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, hD, hD]
  refine ⟨{
    inclusion := W1p0.valueL
    injective := W1p0.valueL_injective
    denseRange := W1p0.denseRange_valueL_two
    isCompactOperator := W1p0.isCompactOperator_valueL (by norm_num) hOmega
    form := (innerSL ℝ).bilinearComp D D
    hermitian u v := by simp [real_inner_comm]
    exists_shifted_coercive := ⟨1, one_pos, 1, fun u ↦ ?_⟩ },
    ⟨fun u ↦ W1p0.valueL_apply u, hform⟩, fun Q hQ ↦ ?_⟩
  · simp only [one_mul, hform, RCLike.re_to_real, real_inner_self_eq_norm_sq, W1p0.valueL_apply]
    rw [add_comm, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Submodule.norm_coe]
  · ext u : 2
    · exact (hQ.inclusion_apply u).trans (W1p0.valueL_apply u).symm
    · ext v
      exact (hQ.form_apply u v).trans (hform u v).symm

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

/-- **Coercivity of the Dirichlet integral** on `H¹₀(Ω)`, in positive dimension: `α ‖u‖² ≤ a(u, u)`
for some `α > 0`, with the norm of `H¹(Ω)`. This is a Poincaré inequality for every open set `Ω`
that has a Dirichlet Laplace pair, that is, with compact value map; `Ω` need not be bounded. -/
theorem exists_pos_mul_norm_sq_le_energy [Nontrivial E] (hP : IsDirichletLaplacePair P) :
    ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u := by
  -- A function in the kernel of the form has vanishing gradient, so the kernel is trivial.
  have hker : P.formKernel = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu ↦
    W1p0.eq_zero_of_gradient_eq_zero (by norm_num)
      (by simpa [hP.energy_eq] using CompactFormPair.energy_eq_zero_of_mem_formKernel hu)
  have htop : P.kernelOrthogonal = ⊤ := eq_top_of_bot_isCompl (hker ▸ P.isCompl_formKernel)
  obtain ⟨c, hc, h⟩ := P.exists_pos_mul_norm_sq_le_energy fun u ↦ by
    rw [hP.energy_eq]
    positivity
  exact ⟨c, hc, fun u ↦ h u (htop ▸ Submodule.mem_top)⟩

end IsDirichletLaplacePair

end General

namespace IsDirichletLaplacePair

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {P : CompactFormPair ℝ (W1p0 mu Omega 2)
    (Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))}

/-- **The min–max values of the pair are the Dirichlet eigenvalues** of `-Δ` on `Ω`, counted with
multiplicity. For an index `k` with `k ≥ dim H¹₀(Ω)` both are `0` by convention. -/
theorem rayleighMinMax_top_eq_dirichletEigenvalue [DecidableEq ι] (hP : IsDirichletLaplacePair P)
    (k : ℕ) : P.rayleighMinMax ⊤ k = dirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 k := by
  have henergy (v : W1p0 mu Omega 2) :
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) = P.energy v := by
    rw [energyFormH1_one_zero_zero_eq_inner, hP.energy_eq, real_inner_self_eq_norm_sq]
  have hfin (W : Submodule ℝ (W1p0 mu Omega 2)) :
      Module.finrank ℝ (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) =
        Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective _ W1p0.valueL_injective W).finrank_eq.symm
  simp only [P.rayleighMinMax_eq_sInf, dirichletEigenvalue_def, hfin, henergy,
    ← hP.inclusion_apply, le_top, true_and]

end IsDirichletLaplacePair

end PDE

end TauCeti
