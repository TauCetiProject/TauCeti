/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.SaddlePoint
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness

/-!
# The Babuška–Brezzi theorem

Let `V` and `Q` be reflexive Banach spaces, and let `a` on `V × V` and `b` on `V × Q` be bounded
bilinear forms, bundled as `A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆`. The saddle-point problem
`TauCeti.IsMixedSolution A B f g u p` asks for `a(u, v) + b(v, p) = f(v)` for all `v` and
`b(u, q) = g(q)` for all `q`. The **Babuška–Brezzi theorem** says that it has a unique solution
for all data `(f, g)` exactly when

* `a` satisfies the two conditions of the Banach–Nečas–Babuška theorem on the kernel `ker B`:
  an inf-sup condition `α ‖v‖ ≤ ‖a(v, ·)|_{ker B}‖` with `α > 0`, and `a(v, w) = 0` for all
  `v ∈ ker B` forces `w = 0` for `w ∈ ker B`; and
* `b` satisfies the inf-sup condition `β ‖q‖ ≤ ‖b(·, q)‖` with `β > 0`.

Coercivity of a real form `a` on `ker B` gives both kernel conditions and makes `ker B`
reflexive, hence unique solvability under the inf-sup condition on `b` for any Banach space `V`.

The forward implication uses the open mapping theorem for the operator
`(u, p) ↦ (a(u, ·) + b(·, p), b(u, ·))` of `V × Q` onto `V⋆ × Q⋆`, Hahn–Banach on `ker B`, and
the closed-range theorem, which identifies the functionals vanishing on `ker B` with the
`b(·, q)` (`ContinuousLinearMap.exists_flip_eq_of_isClosed_range`). The reverse implication needs
only `V` complete, `ker B` reflexive and `Q` reflexive: it lifts `g` through `B`, which is onto
because its transpose restricted to the reflexive `Q` is the bounded-below `B.flip`
(`ContinuousLinearMap.surjective_of_norm_le_norm_comp`), solves on `ker B` by the
Banach–Nečas–Babuška theorem (`ContinuousLinearMap.bijective_iff_infSup`), and recovers `p` from
the closed-range theorem. For reflexive `V` the closed subspace `ker B` is reflexive
(`Submodule.surjective_inclusionInDoubleDual`); in the coercive case it is reflexive by
`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_coercive`.

## Main statements

* `TauCeti.infSup_of_forall_existsUnique_mixedSolution`: unique solvability for all data gives
  the kernel conditions on `a` and the inf-sup condition on `b`.
* `TauCeti.existsUnique_mixedSolution_of_infSup_ker`: the converse, for `V` complete,
  `ker B` reflexive and `Q` reflexive.
* `TauCeti.existsUnique_mixedSolution_iff`: the Babuška–Brezzi theorem.
* `TauCeti.existsUnique_mixedSolution_of_infSup`: coercivity on `ker B` and the inf-sup
  condition on `b` give unique solvability.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 49.13, p. 358.

The reverse implication and the coercive case follow
`NASC/Galerkin/VariationalAndMixed.lean` (`existsUnique_mixedSolution_of_infSup`) of the project
https://github.com/bjbraams/lean-NASC.
-/

public section

open Function NormedSpace ContinuousLinearMap

namespace TauCeti

section RCLike

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}

-- Restrict both arguments of `A` to the constraint kernel once for the two sufficiency proofs.
private noncomputable def kernelForm (A : V →L[𝕜] StrongDual 𝕜 V) (B : V →L[𝕜] StrongDual 𝕜 Q) :
    B.ker →L[𝕜] StrongDual 𝕜 B.ker :=
  A.bilinearComp B.ker.subtypeL B.ker.subtypeL

@[simp] private theorem kernelForm_apply (v : B.ker) :
    kernelForm A B v = (A v).comp B.ker.subtypeL := by
  ext w
  simp [kernelForm]

private theorem kernelForm_conditions_iff {α : ℝ} :
    ((∀ v : B.ker, α * ‖v‖ ≤ ‖kernelForm A B v‖) ∧
      ∀ w : B.ker, (∀ v : B.ker, kernelForm A B v w = 0) → w = 0) ↔
    ((∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖) ∧
      ∀ w : B.ker, (∀ v : B.ker, A v (w : V) = 0) → w = 0) := by
  simp only [kernelForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- **Necessity in the Babuška–Brezzi theorem.** Let `V` be a Banach space and `Q` a reflexive
space. If the saddle-point problem has a unique solution for all data, then `a` satisfies
the inf-sup condition on `ker B` with some `α > 0`, `a(v, w) = 0` for all `v ∈ ker B` forces
`w = 0` on `ker B`, and `b` satisfies the inf-sup condition with some `β > 0`. -/
theorem infSup_of_forall_existsUnique_mixedSolution [CompleteSpace V]
    (hQ : Surjective (inclusionInDoubleDual 𝕜 Q))
    (h : ∀ f g, ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2) :
    ((∃ α > (0 : ℝ), ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖) ∧
        ∀ w : B.ker, (∀ v : B.ker, A v (w : V) = 0) → w = 0) ∧
      ∃ β > (0 : ℝ), ∀ q, β * ‖q‖ ≤ ‖B.flip q‖ := by
  have : CompleteSpace Q := completeSpace_of_surjective_inclusionInDoubleDual hQ
  -- The operator `T (u, p) = (a(u, ·) + b(·, p), b(u, ·))` of the problem is bijective.
  let T : V × Q →L[𝕜] StrongDual 𝕜 V × StrongDual 𝕜 Q :=
    (A.comp (fst 𝕜 V Q) + B.flip.comp (snd 𝕜 V Q)).prod (B.comp (fst 𝕜 V Q))
  have hT (up : V × Q) (f g) : T up = (f, g) ↔ IsMixedSolution A B f g up.1 up.2 := by
    simp only [T, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      coe_fst', coe_snd', Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.first, h.second⟩⟩
  have hbij : Bijective T := by
    refine ⟨fun x y hxy ↦ ?_, fun fg ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h (T y).1 (T y).2
      exact (huniq x ((hT x _ _).1 hxy)).trans (huniq y ((hT y _ _).1 rfl)).symm
    · obtain ⟨up, hup, -⟩ := h fg.1 fg.2
      exact ⟨up, (hT up _ _).2 hup⟩
  -- By the open mapping theorem `‖x‖ ≤ C ‖T x‖` for some `C > 0`.
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  let S : StrongDual 𝕜 V × StrongDual 𝕜 Q →L[𝕜] V × Q := e.symm
  set C := ‖S‖ + 1
  have hC : 0 < C := by positivity
  have hbound (x : V × Q) : ‖x‖ ≤ C * ‖T x‖ :=
    calc ‖x‖ = ‖S (T x)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.ofBijective_symm_apply_apply]
      _ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm _
      _ ≤ C * ‖T x‖ := by gcongr; linarith
  have hBs : Surjective B := fun g ↦ ⟨_, (h 0 g).exists.choose_spec.second⟩
  refine ⟨⟨⟨C⁻¹, inv_pos.2 hC, fun v ↦ ?_⟩, fun w hw ↦ ?_⟩, C⁻¹, inv_pos.2 hC, fun q ↦ ?_⟩
  · -- Extend `a(v, ·)|_{ker B}` to `f` with the same norm; then `a(v, ·) - f = b(·, q)`.
    obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq B.ker ((A v).comp B.ker.subtypeL)
    obtain ⟨q, hq⟩ := exists_flip_eq_of_isClosed_range hQ
      (by rw [LinearMap.range_eq_top.2 hBs, Submodule.top_coe]; exact isClosed_univ)
      (ℓ := A v - f) fun x hx ↦ by
      rw [sub_apply, sub_eq_zero]
      exact (hf ⟨x, hx⟩).symm
    have hv : B v = 0 := LinearMap.mem_ker.1 v.property
    have hTv : T ((v : V), -q) = (f, 0) := by simp [T, hq, hv]
    have := (norm_fst_le ((v : V), -q)).trans (hbound _)
    rw [inv_mul_le_iff₀ hC, ← hfn]
    rwa [hTv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg f)] at this
  · -- Testing the problem with data `(f, 0)` against `w` gives `f w = 0` for every `f`.
    refine Subtype.ext (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ ?_)
    obtain ⟨up, hup, -⟩ := h f 0
    have hw' : B w = 0 := LinearMap.mem_ker.1 w.property
    have hfw := congr($(hup.first) (w : V))
    simp only [add_apply, flip_apply, hw', zero_apply, add_zero] at hfw
    rw [← hfw]
    exact hw ⟨up.1, hup.second⟩
  · -- `T (0, q) = (b(·, q), 0)`.
    have hTq : T (0, q) = (B.flip q, 0) := by simp [T]
    have := (norm_snd_le ((0 : V), q)).trans (hbound _)
    rw [inv_mul_le_iff₀ hC]
    rwa [hTq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at this

/-- **Sufficiency in the Babuška–Brezzi theorem.** Let `V` be a Banach space whose closed
subspace `ker B` is reflexive, and let `Q` be reflexive. If `a` satisfies the inf-sup condition
with constant `α > 0` on `ker B`, `a(v, w) = 0` for all `v ∈ ker B` forces
`w = 0` on `ker B`, and `b` satisfies the inf-sup condition with constant `β > 0`, then the
saddle-point problem has a unique solution for all data. -/
theorem existsUnique_mixedSolution_of_infSup_ker [CompleteSpace V]
    (hK : Surjective (inclusionInDoubleDual 𝕜 B.ker))
    (hQ : Surjective (inclusionInDoubleDual 𝕜 Q)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖)
    (hA' : ∀ w : B.ker, (∀ v : B.ker, A v (w : V) = 0) → w = 0)
    (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) (f : StrongDual 𝕜 V) (g : StrongDual 𝕜 Q) :
    ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2 := by
  have : CompleteSpace Q := completeSpace_of_surjective_inclusionInDoubleDual hQ
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  -- `B` is onto: its transpose, read on `Q` by reflexivity, is `B.flip`, which is bounded below.
  have hBs : Surjective B := B.surjective_of_norm_le_norm_comp (K := ⟨β⁻¹, by positivity⟩)
    fun Φ ↦ by
      obtain ⟨q, rfl⟩ := hQ Φ
      have h1 : ‖inclusionInDoubleDual 𝕜 Q q‖ = ‖q‖ := (inclusionInDoubleDualLi 𝕜).norm_map q
      have h2 : (inclusionInDoubleDual 𝕜 Q q).comp B = B.flip q := by ext; simp
      rw [h1, h2]
      exact (le_inv_mul_iff₀ hβ).2 (hB q)
  obtain ⟨w, hw⟩ := hBs g
  -- Solve `a(z, ·) = f - a(w, ·)` on `ker B` by the Banach–Nečas–Babuška theorem.
  let A₀ := kernelForm A B
  obtain ⟨hA₀, hA₀'⟩ := kernelForm_conditions_iff.2 ⟨hA, hA'⟩
  obtain ⟨z, hz⟩ := ((A₀.bijective_iff_infSup hK).2
    ⟨⟨α, hα, hA₀⟩, hA₀'⟩).2 ((f - A w).comp B.ker.subtypeL)
  have hz' (x : V) (hx : x ∈ B.ker) : A z x = f x - A w x := by
    simpa only [A₀, kernelForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      sub_apply] using congr($hz ⟨x, hx⟩)
  -- The functional `f - a(w + z, ·)` vanishes on `ker B`, so it is `b(·, p)`.
  obtain ⟨p, hp⟩ := exists_flip_eq_of_isClosed_range hQ
    (by rw [LinearMap.range_eq_top.2 hBs, Submodule.top_coe]; exact isClosed_univ)
    (ℓ := f - A (w + z)) fun x hx ↦ by
    simp [hz' x hx]
  have hz0 : B z = 0 := LinearMap.mem_ker.1 z.property
  have hsol : IsMixedSolution A B f g (w + z) p := ⟨by rw [hp]; abel, by simp [hw, hz0]⟩
  refine ⟨(w + z, p), hsol, fun up hup ↦ ?_⟩
  -- Uniqueness: the kernel inf-sup condition makes `a` injective on `ker B`.
  have hAi : Injective A₀ := LinearMap.ker_eq_bot.1
    (ker_eq_bot_of_forall_mul_norm_le hα hA₀)
  have hAk : ∀ u ∈ B.ker, (∀ v ∈ B.ker, A u v = 0) → u = 0 := fun u hu hAu ↦ by
    have h0 : A₀ ⟨u, hu⟩ = 0 := ContinuousLinearMap.ext fun v ↦ by
      simpa only [A₀, kernelForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        zero_apply] using hAu v v.property
    exact congr_arg Subtype.val (hAi (h0.trans A₀.map_zero.symm))
  have hBi : Injective B.flip := LinearMap.ker_eq_bot.1
    (ker_eq_bot_of_forall_mul_norm_le hβ hB)
  obtain ⟨h1, h2⟩ := IsMixedSolution.unique hAk hBi hup hsol
  exact Prod.ext h1 h2

/-- **The Babuška–Brezzi theorem.** For reflexive spaces `V` and `Q`, the saddle-point problem has
a unique solution for all data `(f, g)` if and only if `a` satisfies both conditions of the
Banach–Nečas–Babuška theorem on `ker B` (an inf-sup constant `α > 0`, and injectivity of the
transpose on `ker B`) and `b` satisfies the inf-sup condition with some `β > 0`. Ern–Guermond II,
Theorem 49.13. -/
theorem existsUnique_mixedSolution_iff (hV : Surjective (inclusionInDoubleDual 𝕜 V))
    (hQ : Surjective (inclusionInDoubleDual 𝕜 Q)) (A : V →L[𝕜] StrongDual 𝕜 V)
    (B : V →L[𝕜] StrongDual 𝕜 Q) :
    (∀ f g, ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2) ↔
      ((∃ α > (0 : ℝ), ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖) ∧
        ∀ w : B.ker, (∀ v : B.ker, A v (w : V) = 0) → w = 0) ∧
      ∃ β > (0 : ℝ), ∀ q, β * ‖q‖ ≤ ‖B.flip q‖ := by
  have : CompleteSpace V := completeSpace_of_surjective_inclusionInDoubleDual hV
  exact ⟨infSup_of_forall_existsUnique_mixedSolution hQ, fun ⟨⟨⟨α, hα, hA⟩, hA'⟩, β, hβ, hB⟩ ↦
    existsUnique_mixedSolution_of_infSup_ker
      (B.ker.surjective_inclusionInDoubleDual B.isClosed_ker hV) hQ hα hβ hA hA' hB⟩

end RCLike

/-- **Coercivity on the kernel.** For a real Banach space `V` and a reflexive real space `Q`, if
`α ‖v‖² ≤ a(v, v)` on `ker B` and `b` satisfies the inf-sup condition with constants `α, β > 0`,
then the saddle-point problem has a unique solution for all data. Reflexivity of `V` is not
needed: coercivity makes `ker B` reflexive. -/
theorem existsUnique_mixedSolution_of_infSup {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (hQ : Surjective (inclusionInDoubleDual ℝ Q))
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ Q) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hA : ∀ v ∈ B.ker, α * ‖v‖ ^ 2 ≤ A v v) (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2 := by
  -- The restriction of `a` to the Banach space `ker B` is coercive, so `ker B` is reflexive and
  -- `a` satisfies both kernel conditions there.
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let A₀ := kernelForm A B
  have hA₀c (v : B.ker) : α * ‖v‖ ^ 2 ≤ A₀ v v := by
    simpa only [A₀, kernelForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.norm_coe] using hA v v.property
  obtain ⟨h1, h2⟩ := kernelForm_conditions_iff.1 (A₀.infSup_of_coercive hα hA₀c)
  exact existsUnique_mixedSolution_of_infSup_ker
    (A₀.surjective_inclusionInDoubleDual_of_coercive hα hA₀c) hQ hα hβ
    h1 h2 hB f g

end TauCeti
