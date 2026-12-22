/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness

/-!
# Saddle-point problems

Given bounded bilinear forms `a` on `V × V` and `b` on `V × Q`, bundled as
`A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆` (so `A u v = a(u, v)` and `B v q = b(v, q)`), and data
`f ∈ V⋆`, `g ∈ Q⋆`, the saddle-point (or mixed) problem asks for `(u, p) ∈ V × Q` with

* `a(u, v) + b(v, p) = f(v)` for all `v ∈ V`, and
* `b(u, q) = g(q)` for all `q ∈ Q`.

This is the abstract form of mixed formulations such as the Stokes problem and the mixed form
of a diffusion problem, and its Galerkin approximation on pairs of subspaces gives mixed finite
element methods.

The stability of the problem is governed by two inf-sup conditions with explicit constants:
`α ‖v‖ ≤ ‖a(v, ·)‖` on the kernel `ker B` (the norm being that of the restriction to `ker B`),
and `β ‖q‖ ≤ ‖b(·, q)‖` on `Q`.

## Main definitions and results

* `TauCeti.IsMixedSolution A B f g u p`: `(u, p)` solves the saddle-point problem with data
  `(f, g)`; `TauCeti.isMixedSolution_iff` states it pointwise.
* `TauCeti.IsMixedSolution.unique`: if `w ↦ a(w, ·)` is injective as a map from `ker B` to
  functionals on `ker B`, and `q ↦ b(·, q)` is injective, solutions are unique.
* `TauCeti.existsUnique_isMixedSolution_iff`: the **Babuška–Brezzi theorem**. For `V` reflexive
  and `Q` complete, the problem has exactly one solution for all data if and only if `a` satisfies
  on `ker B` the two conditions of the Banach–Nečas–Babuška theorem and `b` satisfies the inf-sup
  condition.
* `TauCeti.existsUnique_isMixedSolution_of_coercive`: over the reals, coercivity of `a` on
  `ker B` and the inf-sup condition on `b` give exactly one solution for all data.
* `TauCeti.norm_le_of_isMixedSolution`: the a priori bounds
  `‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) ‖g‖ / β` and
  `‖p‖ ≤ (1 + ‖A‖ / α) ‖f‖ / β + (‖A‖ / β²) (1 + ‖A‖ / α) ‖g‖`
  when `V` is reflexive and both inf-sup conditions hold.

The a priori bounds and the existence half of the Babuška–Brezzi theorem lift `g` through `B` by
`TauCeti.exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip`, which needs the
reflexivity of `V` only. Existence then solves the problem on `ker B` by the Banach–Nečas–Babuška
theorem `ContinuousLinearMap.bijective_iff_infSup` and recovers `p` from
`TauCeti.range_flip_eq_orthogonalBilin_ker`: a functional vanishing on `ker B` is `b(·, q)` for
some `q`. Conversely, unique solvability makes `B` onto `Q⋆`, and the open mapping theorem turns
this into the inf-sup condition for `b`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 49.13 and (49.38).
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, §4.2.
-/

public section

open Function NormedSpace

namespace TauCeti

section Basic

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}
  {f f' : StrongDual 𝕜 V} {g g' : StrongDual 𝕜 Q} {u u' : V} {p p' : Q}

variable (A B f g u p) in
/-- `(u, p)` solves the saddle-point problem with data `(f, g)` for the bilinear forms
`a(u, v) = A u v` and `b(v, q) = B v q`: `a(u, v) + b(v, p) = f(v)` for all `v` and
`b(u, q) = g(q)` for all `q`. Both equations are stated as equalities of functionals;
`TauCeti.isMixedSolution_iff` gives the pointwise form. -/
structure IsMixedSolution : Prop where
  /-- The first equation, `a(u, ·) + b(·, p) = f`. -/
  first : A u + B.flip p = f
  /-- The second equation (the constraint), `b(u, ·) = g`. -/
  second : B u = g

/-- The pointwise form of the saddle-point problem: `a(u, v) + b(v, p) = f(v)` for all `v` and
`b(u, q) = g(q)` for all `q`. -/
theorem isMixedSolution_iff :
    IsMixedSolution A B f g u p ↔ (∀ v, A u v + B v p = f v) ∧ ∀ q, B u q = g q := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun q ↦ ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · simpa using congr($(h.first) v)
  · rw [h.second]
  · ext v
    simpa using h.1 v
  · ext q
    exact h.2 q

/-- The saddle-point problem is linear: the difference of two solutions solves the problem with
the difference of the data. -/
theorem IsMixedSolution.sub (h : IsMixedSolution A B f g u p)
    (h' : IsMixedSolution A B f' g' u' p') :
    IsMixedSolution A B (f - f') (g - g') (u - u') (p - p') where
  first := by rw [map_sub, map_sub, ← h.first, ← h'.first]; abel
  second := by rw [map_sub, h.second, h'.second]

/-- **Uniqueness for the saddle-point problem.** If `w ∈ ker B` with `a(w, v) = 0` for all
`v ∈ ker B` forces `w = 0`, and `q ↦ b(·, q)` is injective, then the saddle-point problem has at
most one solution for given data. -/
theorem IsMixedSolution.unique
    (hA : ∀ w ∈ B.ker, (∀ v ∈ B.ker, A w v = 0) → w = 0)
    (hB : Injective B.flip) (h : IsMixedSolution A B f g u p)
    (h' : IsMixedSolution A B f g u' p') : u = u' ∧ p = p' := by
  have hd := h.sub h'
  rw [sub_self, sub_self] at hd
  have hker : u - u' ∈ B.ker := LinearMap.mem_ker.2 hd.second
  have hu : u - u' = 0 := hA _ hker fun v hv ↦ by
    have hv : B v = 0 := LinearMap.mem_ker.1 hv
    simpa [hv] using congr($(hd.first) v)
  refine ⟨sub_eq_zero.1 hu, hB ?_⟩
  have := hd.first
  rwa [hu, map_zero, zero_add, map_sub, sub_eq_zero] at this

end Basic

section Bounds

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}
  {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u : V} {p : Q}

/-- **A priori bounds for the saddle-point problem.** Let `V` be reflexive, let `a` satisfy the
inf-sup condition `α ‖v‖ ≤ ‖a(v, ·)|_{ker B}‖` on `ker B`, and let `b` satisfy the inf-sup
condition `β ‖q‖ ≤ ‖b(·, q)‖` with `0 < α` and `0 < β`. Then every solution `(u, p)` with data
`(f, g)` satisfies `‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) ‖g‖ / β` and
`‖p‖ ≤ (1 + ‖A‖ / α) ‖f‖ / β + (‖A‖ / β²) (1 + ‖A‖ / α) ‖g‖`.
Ern–Guermond II, Theorem 49.13, (49.38a) and (49.38b). -/
theorem norm_le_of_isMixedSolution (hV : Surjective (inclusionInDoubleDual 𝕜 V)) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp (B.ker).subtypeL‖)
    (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) (h : IsMixedSolution A B f g u p) :
    ‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β ∧
      ‖p‖ ≤ (1 + ‖A‖ / α) * ‖f‖ / β + ‖A‖ / β ^ 2 * (1 + ‖A‖ / α) * ‖g‖ := by
  -- Lift `g` to `w` with `B w = g` and `β ‖w‖ ≤ ‖g‖`; then `u - w` lies in `ker B`.
  obtain ⟨w, hw, hwn⟩ := exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip hV B hβ hB g
  have hker : u - w ∈ B.ker := LinearMap.mem_ker.2 (by simp [h.second, hw])
  -- On `ker B`, `a(u - w, v) = f(v) - a(w, v)`, so `α ‖u - w‖ ≤ ‖f‖ + ‖A‖ ‖w‖`.
  have hkern : α * ‖u - w‖ ≤ ‖f‖ + ‖A‖ * ‖w‖ := by
    refine (hA ⟨u - w, hker⟩).trans
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    have hv : B v = 0 := LinearMap.mem_ker.1 v.property
    have hf : A u v = f v := by simpa [hv] using congr($(h.first) (v : V))
    calc ‖(A (u - w)).comp (B.ker).subtypeL v‖ = ‖f v - A w v‖ := by
          simp [hf]
      _ ≤ ‖f v‖ + ‖A w v‖ := norm_sub_le _ _
      _ ≤ ‖f‖ * ‖(v : V)‖ + ‖A‖ * ‖w‖ * ‖(v : V)‖ := by
          grw [f.le_opNorm, (A w).le_opNorm, A.le_opNorm]
      _ = (‖f‖ + ‖A‖ * ‖w‖) * ‖v‖ := by rw [Submodule.norm_coe]; ring
  have hw' : ‖w‖ ≤ ‖g‖ / β := by rwa [le_div_iff₀' hβ]
  have hu : ‖u‖ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β := by
    have hdiff : ‖u - w‖ ≤ (‖f‖ + ‖A‖ * ‖w‖) / α := by rwa [le_div_iff₀' hα]
    calc ‖u‖ ≤ ‖u - w‖ + ‖w‖ := norm_le_norm_sub_add u w
      _ ≤ (‖f‖ + ‖A‖ * ‖w‖) / α + ‖w‖ := by grw [hdiff]
      _ = ‖f‖ / α + (1 + ‖A‖ / α) * ‖w‖ := by ring
      _ ≤ ‖f‖ / α + (1 + ‖A‖ / α) * (‖g‖ / β) := by grw [hw']
      _ = ‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β := by ring
  refine ⟨hu, ?_⟩
  -- `β ‖p‖ ≤ ‖b(·, p)‖ = ‖f - a(u, ·)‖ ≤ ‖f‖ + ‖A‖ ‖u‖`, and then the bound on `u`.
  have hp : β * ‖p‖ ≤ ‖f‖ + ‖A‖ * ‖u‖ :=
    calc β * ‖p‖ ≤ ‖B.flip p‖ := hB p
      _ = ‖f - A u‖ := by rw [← h.first, add_sub_cancel_left]
      _ ≤ ‖f‖ + ‖A u‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖A‖ * ‖u‖ := by grw [A.le_opNorm u]
  calc ‖p‖ ≤ (‖f‖ + ‖A‖ * ‖u‖) / β := by rwa [le_div_iff₀' hβ]
    _ ≤ (‖f‖ + ‖A‖ * (‖f‖ / α + (1 + ‖A‖ / α) * ‖g‖ / β)) / β := by grw [hu]
    _ = (1 + ‖A‖ / α) * ‖f‖ / β + ‖A‖ / β ^ 2 * (1 + ‖A‖ / α) * ‖g‖ := by ring

end Bounds

section WellPosedness

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q}

variable (A B) in
/-- The restriction `w ↦ a(w, ·)|_{ker B}` of `a` to `ker B × ker B`. -/
private noncomputable def kerRestrict : B.ker →L[𝕜] StrongDual 𝕜 B.ker :=
  (ContinuousLinearMap.precomp 𝕜 B.ker.subtypeL).comp (A.comp B.ker.subtypeL)

@[simp]
private theorem kerRestrict_apply (v : B.ker) : kerRestrict A B v = (A v).comp B.ker.subtypeL := by
  ext
  simp [kerRestrict]

/-- On a reflexive `V`, the conditions on `a` in the Babuška–Brezzi theorem are the conditions of
the Banach–Nečas–Babuška theorem for the restriction of `a` to `ker B`. -/
private theorem bijective_kerRestrict_iff (hV : Surjective (inclusionInDoubleDual 𝕜 V)) :
    Bijective (kerRestrict A B) ↔
      (∃ α > 0, ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖) ∧
        ∀ w : B.ker, (∀ v : B.ker, A v w = 0) → w = 0 := by
  have : CompleteSpace V := completeSpace_of_surjective_inclusionInDoubleDual hV
  have hK : IsClosed (B.ker : Set V) := B.isClosed_ker
  have : CompleteSpace B.ker := hK.completeSpace_coe
  rw [(kerRestrict A B).bijective_iff_infSup (B.ker.surjective_inclusionInDoubleDual hK hV)]
  simp

/-- Under the inf-sup condition on `b`, the first equation can be solved for `p` once `a(u, ·) - f`
vanishes on `ker B`. -/
private theorem exists_add_flip_eq [CompleteSpace Q] (hV : Surjective (inclusionInDoubleDual 𝕜 V))
    {β : ℝ} (hβ : 0 < β) (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) {f : StrongDual 𝕜 V} {u : V}
    (hu : ∀ v ∈ B.ker, A u v = f v) : ∃ p, A u + B.flip p = f := by
  obtain ⟨K, hK⟩ := antilipschitzWith_iff_exists_mul_le_norm.2 ⟨β, hβ, hB⟩
  have hφ : f - A u ∈ B.flip.range := by
    rw [range_flip_eq_orthogonalBilin_ker hV B (hK.isClosed_range B.flip.uniformContinuous)]
    refine Submodule.mem_orthogonalBilin.2 fun v hv ↦ ?_
    simp [hu v hv]
  obtain ⟨p, hp⟩ := hφ
  exact ⟨p, by rw [ContinuousLinearMap.coe_coe] at hp; rw [hp, add_sub_cancel]⟩

/-- The forward half of the Babuška–Brezzi theorem: unique solvability for all data makes the
restriction of `a` to `ker B` bijective and gives the inf-sup condition for `b`. -/
private theorem bijective_kerRestrict_of_existsUnique [CompleteSpace Q]
    (hV : Surjective (inclusionInDoubleDual 𝕜 V))
    (hsol : ∀ f g, ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2) :
    Bijective (kerRestrict A B) ∧ ∃ β > 0, ∀ q, β * ‖q‖ ≤ ‖B.flip q‖ := by
  have : CompleteSpace V := completeSpace_of_surjective_inclusionInDoubleDual hV
  -- `B` is onto, since the problem with data `(0, g)` is solvable.
  obtain ⟨β, hβ, hB⟩ := B.exists_pos_mul_norm_le_norm_flip_of_surjective fun g ↦ by
    obtain ⟨⟨u, _⟩, h, -⟩ := hsol 0 g
    exact ⟨u, h.second⟩
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun φ ↦ ?_⟩, β, hβ, hB⟩
  · -- If `a(w, ·)` vanishes on `ker B`, then `(w, p)` solves the problem with zero data for some
    -- `p`, and so does `(0, 0)`.
    obtain ⟨p, hp⟩ := exists_add_flip_eq hV hβ hB (A := A) (f := 0) (u := w) fun v hv ↦ by
      simpa using congr($hw ⟨v, hv⟩)
    have h : IsMixedSolution A B 0 0 w p := ⟨hp, LinearMap.mem_ker.1 w.property⟩
    have h0 : IsMixedSolution A B 0 0 0 0 := ⟨by simp, by simp⟩
    exact Subtype.ext (Prod.ext_iff.1 ((hsol 0 0).unique (y₁ := (w, p)) (y₂ := (0, 0)) h h0)).1
  · -- Extend `φ` to `f ∈ V⋆` by Hahn–Banach; the solution with data `(f, 0)` lies in `ker B`
    -- and the restriction of `a` sends it to `φ`.
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq B.ker φ
    obtain ⟨⟨u, p⟩, h, -⟩ := hsol f 0
    refine ⟨⟨u, LinearMap.mem_ker.2 h.second⟩, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv : B v = 0 := LinearMap.mem_ker.1 v.property
    rw [← hf v]
    simpa [hv] using congr($(h.first) (v : V))

/-- The reverse half of the Babuška–Brezzi theorem: if the restriction of `a` to `ker B` is
bijective and `b` satisfies the inf-sup condition, the problem is uniquely solvable. -/
private theorem existsUnique_of_bijective_kerRestrict [CompleteSpace Q]
    (hV : Surjective (inclusionInDoubleDual 𝕜 V)) (hbij : Bijective (kerRestrict A B)) {β : ℝ}
    (hβ : 0 < β) (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) (f : StrongDual 𝕜 V) (g : StrongDual 𝕜 Q) :
    ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2 := by
  -- Lift `g` to `w`, solve on `ker B` for the correction `u₀`, and recover `p`.
  obtain ⟨w, hw, -⟩ := exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip hV B hβ hB g
  obtain ⟨u₀, hu₀⟩ := hbij.2 ((f - A w).comp B.ker.subtypeL)
  obtain ⟨p, hp⟩ := exists_add_flip_eq hV hβ hB (A := A) (f := f) (u := w + u₀) fun v hv ↦ by
    have h := congr($hu₀ ⟨v, hv⟩)
    simp only [kerRestrict_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      sub_apply] at h
    simp [h]
  have hu₀B : B u₀ = 0 := LinearMap.mem_ker.1 u₀.property
  have h : IsMixedSolution A B f g (w + u₀) p := ⟨hp, by rw [map_add, hw, hu₀B, add_zero]⟩
  refine ⟨(w + u₀, p), h, fun up h' ↦ Prod.ext_iff.2 (h'.unique ?_ ?_ h)⟩
  · intro z hz hzA
    have : kerRestrict A B ⟨z, hz⟩ = kerRestrict A B 0 :=
      ContinuousLinearMap.ext fun v ↦ by simp [hzA v v.property]
    simpa using hbij.1 this
  · exact (injective_iff_map_eq_zero _).2 fun q hq ↦
      norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [hq] using hB q) hβ)

variable [CompleteSpace Q]

/-- **The Babuška–Brezzi theorem.** Let `V` be reflexive and `Q` complete. The saddle-point
problem has exactly one solution for all data `(f, g)` if and only if

* `a` satisfies on `ker B` the two conditions of the Banach–Nečas–Babuška theorem: the inf-sup
  condition `α ‖v‖ ≤ ‖a(v, ·)|_{ker B}‖` for `v ∈ ker B` with some `α > 0`, and, for
  `w ∈ ker B`, `a(v, w) = 0` for all `v ∈ ker B` forces `w = 0`; and
* `b` satisfies the inf-sup condition `β ‖q‖ ≤ ‖b(·, q)‖` with some `β > 0`.

Ern–Guermond II, Theorem 49.13, which assumes both spaces reflexive. -/
theorem existsUnique_isMixedSolution_iff (hV : Surjective (inclusionInDoubleDual 𝕜 V))
    (A : V →L[𝕜] StrongDual 𝕜 V) (B : V →L[𝕜] StrongDual 𝕜 Q) :
    (∀ f g, ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2) ↔
      ((∃ α > 0, ∀ v : B.ker, α * ‖v‖ ≤ ‖(A v).comp B.ker.subtypeL‖) ∧
        ∀ w : B.ker, (∀ v : B.ker, A v w = 0) → w = 0) ∧
      ∃ β > 0, ∀ q, β * ‖q‖ ≤ ‖B.flip q‖ := by
  rw [← bijective_kerRestrict_iff hV]
  refine ⟨bijective_kerRestrict_of_existsUnique hV, fun ⟨hbij, β, hβ, hB⟩ ↦ ?_⟩
  exact existsUnique_of_bijective_kerRestrict hV hbij hβ hB

end WellPosedness

section Coercive

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [CompleteSpace Q]

/-- **Well-posedness under coercivity on the kernel.** Let `V` be a reflexive real space and `Q`
complete. If `a` is coercive on `ker B`, `α ‖v‖² ≤ a(v, v)` with `α > 0`, and `b` satisfies the
inf-sup condition `β ‖q‖ ≤ ‖b(·, q)‖` with `β > 0`, then the saddle-point problem has exactly one
solution for all data. -/
theorem existsUnique_isMixedSolution_of_coercive (hV : Surjective (inclusionInDoubleDual ℝ V))
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ Q) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hA : ∀ v ∈ B.ker, α * ‖v‖ ^ 2 ≤ A v v) (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, IsMixedSolution A B f g up.1 up.2 := by
  -- Coercivity of the restriction of `a` to `ker B` gives both kernel conditions.
  have h := (kerRestrict A B).infSup_of_coercive hα fun v ↦ by simpa using hA v v.property
  refine (existsUnique_isMixedSolution_iff hV A B).2 ⟨⟨⟨α, hα, ?_⟩, ?_⟩, β, hβ, hB⟩ f g
  · simpa using h.1
  · simpa using h.2

end Coercive

end TauCeti
