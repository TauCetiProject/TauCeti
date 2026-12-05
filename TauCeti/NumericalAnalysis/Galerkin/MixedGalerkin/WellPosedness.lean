/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.MixedGalerkin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup

/-!
# Well-posedness of mixed Galerkin methods

Let `A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆` bundle bounded bilinear forms `a(u, v) = A u v` and
`b(v, q) = B v q`, and let `V_h ⊆ V` and `Q_h ⊆ Q` be subspaces with discrete kernel
`K_h = {v ∈ V_h | b(v, q) = 0 for q ∈ Q_h}` (`TauCeti.discreteKernel`). This file shows that for
finite-dimensional `V_h` the discrete saddle-point problem
(`TauCeti.IsDiscreteMixedSolution`) is uniquely solvable for all data exactly when `a` satisfies
an inf-sup condition on `K_h` and `b` the discrete inf-sup condition on `V_h × Q_h`.
These results hold over any nontrivially normed field. For quasi-optimality over real or complex
scalars, see `TauCeti.NumericalAnalysis.Galerkin.MixedGalerkin.QuasiOptimality`.

## Main results

* `TauCeti.IsDiscreteMixedSolution.unique`: uniqueness when `a(z, ·)` vanishes on `K_h` only for
  `z = 0` and `b(·, q)` vanishes on `V_h` only for `q = 0`.
* `ContinuousLinearMap.exists_mem_forall_apply_eq_of_forall_mem_discreteKernel`:
  for finite-dimensional `Q_h`, an algebraic linear functional on `V_h` vanishing on `K_h`
  agrees on `V_h` with `b(·, q)` for some `q ∈ Q_h`.
* `TauCeti.exists_isDiscreteMixedSolution`: existence for finite-dimensional `V_h` under the same
  two conditions.
* `ContinuousLinearMap.existsUnique_isDiscreteMixedSolution_iff`: **discrete well-posedness**. For
  finite-dimensional `V_h`, the discrete problem is uniquely solvable for all data if and only
  if `α_h ‖v‖ ≤ ‖a(v, ·)|_{K_h}‖` on `K_h` and `β_h ‖q‖ ≤ ‖b(·, q)|_{V_h}‖` on `Q_h` for some
  `α_h, β_h > 0`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Proposition 50.1 and Corollary 50.5.
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, §5.2.
-/

public section

open Function Module NormedSpace TauCeti

section WellPosedness

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f f' : StrongDual 𝕜 V} {g g' : StrongDual 𝕜 Q} {u u' : V} {p p' : Q}

namespace TauCeti

/-- **Uniqueness for the discrete saddle-point problem.** If `z ∈ K_h` with `a(z, v) = 0` for all
`v ∈ K_h` forces `z = 0`, and `q ∈ Q_h` with `b(v, q) = 0` for all `v ∈ V_h` forces `q = 0`,
then the discrete problem has at most one solution for given data. -/
theorem IsDiscreteMixedSolution.unique
    (hA : ∀ z ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A z v = 0) → z = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0)
    (h : IsDiscreteMixedSolution A B Vh Qh f g u p)
    (h' : IsDiscreteMixedSolution A B Vh Qh f g u' p') : u = u' ∧ p = p' := by
  have hd := h.sub h'
  rw [sub_self, sub_self] at hd
  have hker : u - u' ∈ discreteKernel B Vh Qh :=
    mem_discreteKernel.2 ⟨hd.mem_left, fun q hq ↦ by simpa using hd.second q hq⟩
  -- On `K_h`, `b(v, p - p') = 0` since `p - p' ∈ Q_h`, so the first equation gives `a = 0`.
  have hu : u - u' = 0 := hA _ hker fun v hv ↦ by
    have h₁ := hd.first v (mem_discreteKernel.1 hv).1
    rwa [(mem_discreteKernel.1 hv).2 _ hd.mem_right, add_zero] at h₁
  refine ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (hB _ hd.mem_right fun v hv ↦ ?_)⟩
  simpa [hu] using hd.first v hv

end TauCeti

namespace ContinuousLinearMap

variable (B Vh Qh) in
/-- For finite-dimensional `Q_h`, a functional `φ` vanishing on the discrete kernel `K_h` agrees
on `V_h` with `b(·, q)` for some `q ∈ Q_h`. Here `φ` is an algebraic linear functional
on `V_h`; the functionals `b(·, q)|_{V_h}`, `q ∈ Q_h`, form the annihilator of `K_h`. -/
theorem exists_mem_forall_apply_eq_of_forall_mem_discreteKernel [FiniteDimensional 𝕜 Qh]
    (φ : Dual 𝕜 Vh) (hφ : ∀ v : Vh, v.val ∈ discreteKernel B Vh Qh → φ v = 0) :
    ∃ q ∈ Qh, ∀ v : Vh, φ v = B v q := by
  -- `b` as a linear map from `V_h` to the algebraic dual of `Q_h`; its kernel is `K_h`.
  let b : Vh →ₗ[𝕜] Dual 𝕜 Qh := ContinuousLinearMap.coeLM 𝕜 ∘ₗ
    (B.bilinearComp Vh.subtypeL Qh.subtypeL).toLinearMap
  have hb (v : Vh) (q : Qh) : b v q = B v q := by simp [b]
  have hmem : φ ∈ (LinearMap.ker b).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ hφ v (mem_discreteKernel.2
      ⟨v.property, fun q hq ↦ ?_⟩)
    rw [← hb v ⟨q, hq⟩, LinearMap.mem_ker.1 hv, LinearMap.zero_apply]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  obtain ⟨q, rfl⟩ := (evalEquiv 𝕜 Qh).surjective ψ
  refine ⟨q, q.property, fun v ↦ ?_⟩
  have := LinearMap.congr_fun hψ v
  simp only [evalEquiv_apply, LinearMap.dualMap_apply, Dual.eval_apply, hb] at this
  exact this.symm

end ContinuousLinearMap

namespace TauCeti

/-- **Existence for the discrete saddle-point problem.** For finite-dimensional `V_h`, if
`z ∈ K_h` with `a(z, v) = 0` for all `v ∈ K_h` forces `z = 0`, and `q ∈ Q_h` with `b(v, q) = 0`
for all `v ∈ V_h` forces `q = 0`, then the discrete problem has a solution for all data. -/
theorem exists_isDiscreteMixedSolution [FiniteDimensional 𝕜 Vh]
    (hA : ∀ z ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A z v = 0) → z = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0) (f : StrongDual 𝕜 V)
    (g : StrongDual 𝕜 Q) : ∃ uh ph, IsDiscreteMixedSolution A B Vh Qh f g uh ph := by
  have := B.flip.finiteDimensional_of_restrict_injective Qh Vh hB
  -- The discrete operator is injective, hence surjective by dimension.
  -- The discrete operator `(u, p) ↦ (a(u, ·) + b(·, p), b(u, ·))` from `V_h × Q_h` to the
  -- algebraic dual of `V_h × Q_h`.
  let T : Vh × Qh →ₗ[𝕜] Dual 𝕜 Vh × Dual 𝕜 Qh :=
    ((ContinuousLinearMap.coeLM 𝕜).prodMap (ContinuousLinearMap.coeLM 𝕜)) ∘ₗ
      ((((A.bilinearComp Vh.subtypeL Vh.subtypeL).coprod
        (B.bilinearComp Vh.subtypeL Qh.subtypeL).flip).prod
        (B.bilinearComp Vh.subtypeL Qh.subtypeL ∘L
          ContinuousLinearMap.fst 𝕜 Vh Qh)) : Vh × Qh →L[𝕜] _).toLinearMap
  -- `T x` is the restriction of the data `(f, g)` exactly when `x` solves the discrete problem.
  have hT (x : Vh × Qh) (f : StrongDual 𝕜 V) (g : StrongDual 𝕜 Q) :
      T x = ((f.comp Vh.subtypeL).toLinearMap, (g.comp Qh.subtypeL).toLinearMap) ↔
        IsDiscreteMixedSolution A B Vh Qh f g x.1 x.2 := by
    constructor
    · intro h
      refine ⟨x.1.property, x.2.property, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
      · simpa [T] using LinearMap.congr_fun (congrArg Prod.fst h) ⟨v, hv⟩
      · simpa [T] using LinearMap.congr_fun (congrArg Prod.snd h) ⟨q, hq⟩
    · intro h
      apply Prod.ext <;> ext v
      · simpa [T] using h.first v v.property
      · simpa [T] using h.second v v.property
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx ↦ ?_
    have hx' := (hT x 0 0).1 (by rw [hx]; ext <;> simp)
    obtain ⟨h₁, h₂⟩ := hx'.unique hA hB isDiscreteMixedSolution_zero
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have hdim : finrank 𝕜 (Vh × Qh) = finrank 𝕜 (Dual 𝕜 Vh × Dual 𝕜 Qh) := by
    simp only [finrank_prod, Subspace.dual_finrank_eq]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    ((f.comp Vh.subtypeL).toLinearMap, (g.comp Qh.subtypeL).toLinearMap)
  exact ⟨x.1, x.2, (hT x f g).1 hx⟩

end TauCeti

namespace ContinuousLinearMap

variable (A B Vh Qh) in
/-- **Discrete well-posedness.** For finite-dimensional `V_h`, the discrete saddle-point problem
has exactly one solution for all data `(f, g)` if and only if `a` satisfies the inf-sup
condition `α_h ‖v‖ ≤ ‖a(v, ·)|_{K_h}‖` on the discrete kernel `K_h` and `b` the discrete
inf-sup condition `β_h ‖q‖ ≤ ‖b(·, q)|_{V_h}‖` on `Q_h`, for some `α_h, β_h > 0`. Each side forces
`Q_h` to be finite-dimensional, since `q ↦ b(·, q)` then embeds `Q_h` into the dual of `V_h`.
Ern–Guermond II, Proposition 50.1. -/
theorem existsUnique_isDiscreteMixedSolution_iff [FiniteDimensional 𝕜 Vh] :
    (∀ f g, ∃! up : V × Q, IsDiscreteMixedSolution A B Vh Qh f g up.1 up.2) ↔
      (∃ αh > (0 : ℝ), ∀ v : discreteKernel B Vh Qh,
          αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) ∧
        ∃ βh > (0 : ℝ), ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖ := by
  have : FiniteDimensional 𝕜 (discreteKernel B Vh Qh) :=
    Submodule.finiteDimensional_of_le (S₂ := Vh) fun _ hv ↦ (mem_discreteKernel.1 hv).1
  -- The inf-sup conditions say that the restricted forms are nondegenerate; for `b` this makes
  -- `Q_h` finite-dimensional.
  have hβ : (∃ βh > (0 : ℝ), ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) ↔
      ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0 := by
    refine ⟨fun ⟨βh, hβh, h⟩ q hq hq0 ↦ ?_, fun h ↦ ?_⟩
    · let T := B.flip.bilinearComp Qh.subtypeL Vh.subtypeL
      have hTq (q : Qh) : T q = (B.flip q).comp Vh.subtypeL := by ext v; simp [T]
      obtain ⟨K, hK⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := T)).mpr (by
        simpa only [hTq] using (⟨βh, hβh, h⟩ : ∃ β > 0,
          ∀ q : Qh, β * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖))
      have hinj := (injective_iff_map_eq_zero T).1 hK.injective
      simpa using hinj ⟨q, hq⟩ (by
        ext v
        simpa [T] using hq0 v v.property)
    · have := B.flip.finiteDimensional_of_restrict_injective Qh Vh h
      rw [ContinuousLinearMap.exists_infSup_restrict_iff]
      simpa [ContinuousLinearMap.ext_iff] using h
  rw [hβ, ContinuousLinearMap.exists_infSup_restrict_iff]
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, zero_apply, Subtype.forall, Submodule.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ f g ↦ ?_⟩
  · -- The discrete problem with zero data has only the zero solution.
    have h0 (u : V) (p : Q) (hup : IsDiscreteMixedSolution A B Vh Qh 0 0 u p) : u = 0 ∧ p = 0 :=
      Prod.ext_iff.1 ((h 0 0).unique (y₁ := (u, p)) (y₂ := (0, 0)) hup
        isDiscreteMixedSolution_zero)
    have hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0 := fun q hq hBq ↦
      (h0 0 q ⟨Vh.zero_mem, hq, fun v hv ↦ by simpa using hBq v hv, by simp⟩).2
    have := B.flip.finiteDimensional_of_restrict_injective Qh Vh hB
    refine ⟨fun z hz hAz ↦ ?_, hB⟩
    -- `a(z, ·)` vanishes on `K_h`, so it agrees on `V_h` with `b(·, q)` for some `q ∈ Q_h`.
    obtain ⟨q, hq, hφ⟩ :=
      B.exists_mem_forall_apply_eq_of_forall_mem_discreteKernel Vh Qh
        ((A z).toLinearMap ∘ₗ Vh.subtype) (fun v hv ↦ hAz v hv)
    refine (h0 z (-q) ⟨(mem_discreteKernel.1 hz).1, Qh.neg_mem hq, fun v hv ↦ ?_,
      fun q' hq' ↦ ?_⟩).1
    · have hφv : A z v = B v q := by simpa using hφ ⟨v, hv⟩
      simp [hφv]
    · simpa using (mem_discreteKernel.1 hz).2 q' hq'
  · obtain ⟨uh, ph, h⟩ := exists_isDiscreteMixedSolution hA hB f g
    exact ⟨(uh, ph), h, fun up hup ↦ Prod.ext_iff.2 (hup.unique hA hB h)⟩

end ContinuousLinearMap

end WellPosedness
