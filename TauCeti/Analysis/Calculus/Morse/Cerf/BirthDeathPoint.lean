/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Persistence
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.SeparatedSum
import TauCeti.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Birth–death points of a single function

A critical point `x` of a function `f : E → ℝ` on a real normed space is a
**birth–death point** (`TauCeti.IsBirthDeathPoint f x`) when `f` is `C³` at `x`, the Hessian of
`f` at `x` has a kernel of dimension one, and the third derivative of `f` at `x` does not vanish
on the nonzero vectors `v` of that kernel: `D³f_x (v, v, v) ≠ 0`. This is the mildest degeneracy
of a critical point, the `A₂` singularity of `x³`, and the only one met by a generic
one-parameter family of functions (Cerf). Its index is the Morse index `TauCeti.morseIndex f x`,
the negative index of inertia of the Hessian.

A one-parameter family `f t` passes **transversally** through a birth–death point `x` of `f t`
(`TauCeti.IsTransverseBirthDeath f t x`) when the parameter derivative of the differential does
not vanish on a nonzero vector `v` of the kernel of the Hessian: `∂ₜ (d(f t)_x) v ≠ 0`. At a
birth–death point the kernel is the line `ℝ v` (`TauCeti.IsBirthDeathPoint.ker_eq_span_singleton`),
so this does not depend on the choice of `v`
(`TauCeti.IsBirthDeathPoint.isTransverseBirthDeath_iff`).

These two conditions are the pointwise form of the condition
`TauCeti.HasBirthDeathCriticalPointsOn`, which asks that the family be transverse at each of its
critical points, meaning that the derivative of the parametrized differential `(t, x) ↦ d(f t)_x`
is onto, and that the third derivative does not vanish along the kernel of the Hessian. For a
family that is jointly `C³` at `(t, x)`, with `x` a critical point of `f t`, the family has only
birth–death degeneracies at `(t, x)` exactly when `x` is a nondegenerate critical point of `f t`,
or a birth–death point of `f t` through which the family passes transversally
(`TauCeti.hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero`). So the genericity
theorems for `TauCeti.HasBirthDeathCriticalPointsOn` say that every degenerate critical point of a
generic family is a transversally crossed birth–death point.

Being a birth–death point does not depend on the coordinates: for a `C³` change of coordinates
`φ` with invertible derivative at `b`, `b` is a birth–death point of `f ∘ φ` exactly when `φ b` is
one of `f` (`TauCeti.isBirthDeathPoint_comp_iff`). The Hessian is transported by `Dφ(b)` at a
critical point, and so is the third derivative along the kernel of the Hessian, where the extra
term `3 D²f(D²φ (v, v), Dφ v)` of the chain rule vanishes.

## Main definitions

* `TauCeti.IsBirthDeathPoint f x`: `x` is a birth–death point of `f`.
* `TauCeti.IsTransverseBirthDeath f t x`: the family `f` passes transversally through `x` at `t`.

## Main results

* `TauCeti.IsBirthDeathPoint.ker_eq_span_singleton`: the kernel of the Hessian at a birth–death
  point is spanned by any of its nonzero vectors.
* `TauCeti.IsBirthDeathPoint.not_isNondegenerateCriticalPoint`: a birth–death point is degenerate.
* `TauCeti.isBirthDeathPoint_comp_iff`: invariance under a change of coordinates.
* `TauCeti.IsBirthDeathPoint.comp_fst_add_comp_snd`: adding a nondegenerate critical point in
  further variables keeps a birth–death point.
* `TauCeti.IsBirthDeathPoint.isTransverseBirthDeath_iff`: transversality tested on the whole
  kernel of the Hessian.
* `TauCeti.hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero`: at a critical point,
  a family has only birth–death degeneracies exactly when the critical point is nondegenerate or a
  transversally crossed birth–death point; at a birth–death point this is transversality
  (`TauCeti.IsBirthDeathPoint.hasBirthDeathCriticalPointsOn_singleton_iff`).
* `TauCeti.isBirthDeathPoint_birthDeathPotential_zero` and
  `TauCeti.isTransverseBirthDeath_birthDeathPotential`: the model `x³ / 3` has a birth–death point
  at `0`, through which the family `x³ / 3 - s x` passes transversally, whereas the constant
  family `x³ / 3` does not (`TauCeti.not_isTransverseBirthDeath_birthDeathPotential_zero`).

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* F. Laudenbach, *A proof of Reidemeister–Singer's theorem by Cerf's methods*, Ann. Fac. Sci.
  Toulouse Math. (6) **23** (2014), 197–221, §1.
-/

public section

open Function Module Set Filter
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### Birth–death points of a function -/

section Point

variable {f g : E → ℝ} {x : E}

/-- A **birth–death point** of `f : E → ℝ` is a critical point `x` at which `f` is `C³`, the
Hessian of `f` has a kernel of dimension one, and the third derivative of `f` does not vanish on
the nonzero vectors `v` of that kernel: `D³f_x (v, v, v) ≠ 0`. The model is the `A₂` singularity
of `y³` at `0`, stabilized by a nondegenerate quadratic form in further variables, as in
`y₁³ / 3 - y₂² + y₃²` (`TauCeti.IsBirthDeathPoint.comp_fst_add_comp_snd`). -/
structure IsBirthDeathPoint (f : E → ℝ) (x : E) : Prop where
  /-- `f` is three times continuously differentiable at `x`. -/
  contDiffAt : ContDiffAt ℝ 3 f x
  /-- The differential of `f` vanishes at `x`. -/
  fderiv_eq_zero : fderiv ℝ f x = 0
  /-- The kernel of the Hessian of `f` at `x` is a line. -/
  finrank_ker : finrank ℝ (fderiv ℝ (fderiv ℝ f) x).ker = 1
  /-- The third derivative does not vanish on the nonzero vectors of the kernel of the Hessian. -/
  eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 →
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v = 0 → v = 0

/-- The introduction and elimination rule for `IsBirthDeathPoint`. -/
theorem isBirthDeathPoint_iff : IsBirthDeathPoint f x ↔
    ContDiffAt ℝ 3 f x ∧ fderiv ℝ f x = 0 ∧ finrank ℝ (fderiv ℝ (fderiv ℝ f) x).ker = 1 ∧
      ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v = 0 →
        v = 0 :=
  ⟨fun h ↦ ⟨h.contDiffAt, h.fderiv_eq_zero, h.finrank_ker,
    h.eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

namespace IsBirthDeathPoint

/-- The kernel of the Hessian at a birth–death point contains a nonzero vector. -/
theorem exists_ne_zero (h : IsBirthDeathPoint f x) :
    ∃ v, fderiv ℝ (fderiv ℝ f) x v = 0 ∧ v ≠ 0 := by
  have hne : (fderiv ℝ (fderiv ℝ f) x).ker ≠ ⊥ := fun h0 ↦ by
    have h1 := h.finrank_ker
    rw [h0, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv, hv0⟩

/-- **The kernel of the Hessian at a birth–death point is the line spanned by any of its nonzero
vectors.** -/
theorem ker_eq_span_singleton (h : IsBirthDeathPoint f x) {v : E}
    (hv : fderiv ℝ (fderiv ℝ f) x v = 0) (hv0 : v ≠ 0) :
    (fderiv ℝ (fderiv ℝ f) x).ker = ℝ ∙ v :=
  have : FiniteDimensional ℝ (fderiv ℝ (fderiv ℝ f) x).ker :=
    Module.finite_of_finrank_pos (by rw [h.finrank_ker]; exact one_pos)
  (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 hv))
    (by rw [h.finrank_ker, finrank_span_singleton hv0])).symm

/-- At a birth–death point every vector of the kernel of the Hessian is a multiple of any nonzero
kernel vector `v`. -/
theorem exists_eq_smul (h : IsBirthDeathPoint f x) {v : E}
    (hv : fderiv ℝ (fderiv ℝ f) x v = 0) (hv0 : v ≠ 0) {u : E}
    (hu : fderiv ℝ (fderiv ℝ f) x u = 0) : ∃ c : ℝ, u = c • v := by
  have huK : u ∈ (fderiv ℝ (fderiv ℝ f) x).ker := hu
  rw [h.ker_eq_span_singleton hv hv0] at huK
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 huK
  exact ⟨c, hc.symm⟩

/-- **A birth–death point is a degenerate critical point**: its Hessian has a nonzero kernel. -/
theorem not_isNondegenerateCriticalPoint (h : IsBirthDeathPoint f x) :
    ¬ IsNondegenerateCriticalPoint f x := fun hnd ↦ by
  obtain ⟨v, hv, hv0⟩ := h.exists_ne_zero
  obtain ⟨e, he⟩ := hnd.isInvertible
  rw [← he] at hv
  exact hv0 (by simpa using hv)

/-- **Locality.** Being a birth–death point depends only on the germ of the function. -/
theorem congr_of_eventuallyEq (h : IsBirthDeathPoint f x) (hg : f =ᶠ[𝓝 x] g) :
    IsBirthDeathPoint g x := by
  have h₁ : fderiv ℝ g x = fderiv ℝ f x := hg.symm.fderiv_eq
  have h₂ : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := hg.symm.fderiv.fderiv_eq
  have h₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    hg.symm.fderiv.fderiv.fderiv_eq
  exact ⟨h.contDiffAt.congr_of_eventuallyEq hg.symm, h₁ ▸ h.fderiv_eq_zero,
    h₂ ▸ h.finrank_ker, h₂ ▸ h₃ ▸ h.eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero⟩

end IsBirthDeathPoint

/-- Whether `x` is a birth–death point depends only on the germ of the function at `x`. -/
theorem _root_.Filter.EventuallyEq.isBirthDeathPoint_iff (hg : f =ᶠ[𝓝 x] g) :
    IsBirthDeathPoint f x ↔ IsBirthDeathPoint g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hg, fun h ↦ h.congr_of_eventuallyEq hg.symm⟩

/-- **Birth–death points do not depend on the coordinates.** Let `φ : F → E` be `C³` at `b` with
invertible derivative there, and `f` be `C³` at `φ b`. Then `b` is a birth–death point of `f ∘ φ`
exactly when `φ b` is a birth–death point of `f`. At a critical point the Hessian of `f ∘ φ` is
that of `f` read through `Dφ(b)`, and along the kernel of the Hessian so is the third
derivative. -/
theorem isBirthDeathPoint_comp_iff {φ : F → E}
    {b : F} (hf : ContDiffAt ℝ 3 f (φ b)) (hφ : ContDiffAt ℝ 3 φ b)
    (hinv : (fderiv ℝ φ b).IsInvertible) :
    IsBirthDeathPoint (f ∘ φ) b ↔ IsBirthDeathPoint f (φ b) := by
  have hcrit : fderiv ℝ (f ∘ φ) b = 0 ↔ fderiv ℝ f (φ b) = 0 :=
    fderiv_comp_eq_zero_iff_of_isInvertible (hf.differentiableAt (by norm_num)) hinv
  simp only [isBirthDeathPoint_iff, hf, hf.comp b hφ, true_and, hcrit]
  refine and_congr_right fun hc ↦ ?_
  obtain ⟨e, he⟩ := hinv
  -- At the critical point the Hessian of `f ∘ φ` is that of `f`, read through `e`.
  have hHker (v : F) : fderiv ℝ (fderiv ℝ (f ∘ φ)) b v = 0 ↔
      fderiv ℝ (fderiv ℝ f) (φ b) (e v) = 0 := by
    have hH : fderiv ℝ (fderiv ℝ (f ∘ φ)) b v =
        (fderiv ℝ (fderiv ℝ f) (φ b) (e v)).comp (e : F →L[ℝ] E) := by
      ext w
      have key := fderiv_fderiv_comp_apply_of_fderiv_eq_zero (hf.of_le (by norm_num))
        (hφ.of_le (by norm_num)) hc v w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      simpa only [← he, ContinuousLinearEquiv.coe_coe] using key
    rw [hH, ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff]
  have hker : (fderiv ℝ (fderiv ℝ (f ∘ φ)) b).ker =
      ((fderiv ℝ (fderiv ℝ f) (φ b)).ker).comap (e.toLinearEquiv : F →ₗ[ℝ] E) := by
    ext v
    simpa using hHker v
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [e.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  rw [hHker, e.map_eq_zero_iff]
  refine imp_congr_right fun hv ↦ ?_
  have h₃ := fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero hf hφ hc (v := v)
    (by rw [← he]; exact hv)
  rw [← he, ContinuousLinearEquiv.coe_coe] at h₃
  rw [h₃]

/-- A birth–death point of `f` read in coordinates `φ` (a `C³` map with invertible derivative at
`b`) is a birth–death point of `f ∘ φ`. -/
theorem IsBirthDeathPoint.comp {φ : F → E}
    {b : F} (h : IsBirthDeathPoint f (φ b)) (hφ : ContDiffAt ℝ 3 φ b)
    (hinv : (fderiv ℝ φ b).IsInvertible) : IsBirthDeathPoint (f ∘ φ) b :=
  (isBirthDeathPoint_comp_iff h.contDiffAt hφ hinv).2 h

/-- **Stabilization of a birth–death point.** If `a` is a birth–death point of `φ` and `b` a
nondegenerate critical point of `ψ`, at which `ψ` is `C³`, then `(a, b)` is a birth–death point of
the separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd`: the kernel of its Hessian is that of `φ`, placed
in the first factor, along which the third derivative is that of `φ`. Its Morse index is the sum
of those of `φ` and `ψ` (`TauCeti.morseIndex_comp_fst_add_comp_snd`). Cerf's normal form
`y³ / 3 - Σ_{i < λ} zᵢ² + Σ_{i ≥ λ} zᵢ²` is a birth–death point of this shape. -/
theorem IsBirthDeathPoint.comp_fst_add_comp_snd
    {φ : E → ℝ} {ψ : F → ℝ} {a : E} {b : F} (hφ : IsBirthDeathPoint φ a)
    (hψ : IsNondegenerateCriticalPoint ψ b) (hψ3 : ContDiffAt ℝ 3 ψ b) :
    IsBirthDeathPoint (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) := by
  obtain ⟨e, he⟩ := hψ.isInvertible
  -- A vector lies in the kernel of the Hessian of the sum exactly when its first component lies in
  -- the kernel of the Hessian of `φ` and its second component vanishes.
  have hker (v : E × F) : fderiv ℝ (fderiv ℝ (φ ∘ Prod.fst + ψ ∘ Prod.snd)) (a, b) v = 0 ↔
      fderiv ℝ (fderiv ℝ φ) a v.1 = 0 ∧ v.2 = 0 := by
    rw [fderiv_fderiv_comp_fst_add_comp_snd (hφ.contDiffAt.of_le (by norm_num))
      (hψ.contDiffAt), ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.map_eq_zero_iff, ← he, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, Prod.mk_eq_zero, ContinuousLinearEquiv.coe_coe, e.map_eq_zero_iff]
  have hK : (fderiv ℝ (fderiv ℝ (φ ∘ Prod.fst + ψ ∘ Prod.snd)) (a, b)).ker =
      ((fderiv ℝ (fderiv ℝ φ) a).ker).map (LinearMap.inl ℝ E F) := by
    ext ⟨v, w⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hker, Submodule.mem_map]
    constructor
    · rintro ⟨hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨u, hu, huv⟩
      simp only [LinearMap.inl_apply, Prod.mk.injEq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact ⟨hu, rfl⟩
  refine ⟨(hφ.contDiffAt.comp _ contDiffAt_fst).add (hψ3.comp _ contDiffAt_snd),
    (fderiv_comp_fst_add_comp_snd_eq_zero_iff (hφ.contDiffAt.differentiableAt (by norm_num))
      (hψ.contDiffAt.differentiableAt (by norm_num))).2 ⟨hφ.fderiv_eq_zero, hψ.fderiv_eq_zero⟩,
    ?_, fun v hv h3 ↦ ?_⟩
  · rw [hK, ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,
      hφ.finrank_ker]
  · obtain ⟨hv₁, hv₂⟩ := (hker v).1 hv
    obtain ⟨v₁, v₂⟩ := v
    simp only at hv₁ hv₂
    subst hv₂
    -- The third derivative of the sum along `(v₁, 0)` is that of `φ` along `v₁`.
    have hD3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (φ ∘ Prod.fst + ψ ∘ Prod.snd))) (a, b) (v₁, 0)
        (v₁, 0) (v₁, 0) = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) a v₁ v₁ v₁ := by
      have e₁ := iteratedFDeriv_three_apply (𝕜 := ℝ) (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b)
        (fun _ ↦ ((v₁, 0) : E × F))
      have e₂ := iteratedFDeriv_three_apply (𝕜 := ℝ) φ a (fun _ ↦ v₁)
      rw [← e₁, ← e₂, iteratedFDeriv_comp_fst_add_comp_snd_apply hφ.contDiffAt hψ3,
        add_eq_left]
      exact (iteratedFDeriv ℝ 3 ψ b).map_zero
    rw [hD3] at h3
    rw [hφ.eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero v₁ hv₁ h3, Prod.mk_zero_zero]

end Point

/-! ### Transverse passage of a family through a birth–death point -/

section Family

variable {f : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- A one-parameter family `f t` **passes transversally** through `x` at the parameter `t` when
the parameter derivative of the differential does not vanish on some nonzero vector `v` of the
kernel of the Hessian of `f t` at `x`: `∂ₜ (d(f t)_x) v ≠ 0`. At a birth–death point of `f t` the
kernel is a line, and this does not depend on `v`
(`TauCeti.IsBirthDeathPoint.isTransverseBirthDeath_iff`). -/
def IsTransverseBirthDeath (f : ℝ → E → ℝ) (t : ℝ) (x : E) : Prop :=
  ∃ v, fderiv ℝ (fderiv ℝ (f t)) x v = 0 ∧ v ≠ 0 ∧ deriv (fun s ↦ fderiv ℝ (f s) x) t v ≠ 0

/-- The introduction and elimination rule for `IsTransverseBirthDeath`. -/
theorem isTransverseBirthDeath_iff : IsTransverseBirthDeath f t x ↔
    ∃ v, fderiv ℝ (fderiv ℝ (f t)) x v = 0 ∧ v ≠ 0 ∧
      deriv (fun s ↦ fderiv ℝ (f s) x) t v ≠ 0 :=
  Iff.rfl

/-- **Transversality at a birth–death point is tested on the whole kernel.** At a birth–death
point `x` of `f t`, the family passes transversally through `x` exactly when the parameter
derivative `∂ₜ (d(f t)_x)` is injective on the kernel of the Hessian of `f t` at `x`. -/
theorem IsBirthDeathPoint.isTransverseBirthDeath_iff
    (h : IsBirthDeathPoint (f t) x) :
    IsTransverseBirthDeath f t x ↔ ∀ v, fderiv ℝ (fderiv ℝ (f t)) x v = 0 →
      deriv (fun s ↦ fderiv ℝ (f s) x) t v = 0 → v = 0 := by
  refine ⟨fun ⟨w, hw, hw0, hdw⟩ v hv hdv ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := h.exists_eq_smul hw hw0 hv
    rw [map_smul, smul_eq_zero] at hdv
    exact smul_eq_zero.2 (hdv.imp_right fun h' ↦ absurd h' hdw)
  · obtain ⟨v, hv, hv0⟩ := h.exists_ne_zero
    exact ⟨v, hv, hv0, fun hdv ↦ hv0 (H v hv hdv)⟩

/-- **Birth–death degeneracies at a critical point.** Let the family `f` be jointly `C³` at
`(t, x)`, and `x` be a critical point of `f t`. Then `f` has only birth–death degeneracies at
`(t, x)` exactly when `x` is a nondegenerate critical point of `f t`, or a birth–death point of
`f t` through which the family passes transversally. -/
theorem hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero [FiniteDimensional ℝ E]
    (hf : ContDiffAt ℝ 3 (uncurry f) (t, x)) (hc : fderiv ℝ (f t) x = 0) :
    HasBirthDeathCriticalPointsOn f {(t, x)} ↔ IsNondegenerateCriticalPoint (f t) x ∨
      IsBirthDeathPoint (f t) x ∧ IsTransverseBirthDeath f t x := by
  have hf2 : ContDiffAt ℝ 2 (uncurry f) (t, x) := hf.of_le (by norm_num)
  have hft : ContDiffAt ℝ 3 (f t) x := hf.comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine or_iff_not_imp_left.2 fun hdeg ↦ ?_
    obtain ⟨-, h3⟩ := hasBirthDeathCriticalPointsOn_iff.1 h (mem_singleton (t, x)) hc
    obtain ⟨v, hker, hmul⟩ := h.exists_ker_eq_span_singleton_and_mul_ne_zero hf2 hc hdeg
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hmul
    have hv : fderiv ℝ (fderiv ℝ (f t)) x v = 0 := by
      have : v ∈ (fderiv ℝ (fderiv ℝ (f t)) x).ker := hker ▸ Submodule.mem_span_singleton_self v
      exact this
    exact ⟨⟨hft, hc, by rw [hker, finrank_span_singleton hv0], h3⟩,
      v, hv, hv0, right_ne_zero_of_mul hmul⟩
  · rintro (hnd | ⟨hbd, htr⟩)
    · refine hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint ?_ ?_ <;>
        simp only [mem_singleton_iff, forall_eq]
      · exact fun _ ↦ hf2
      · exact fun _ ↦ hnd
    · simp only [hasBirthDeathCriticalPointsOn_iff, mem_singleton_iff, forall_eq]
      exact fun _ ↦ ⟨(surjective_fderiv_fderiv_iff hf2).2 (hbd.isTransverseBirthDeath_iff.1 htr),
        hbd.eq_zero_of_fderiv_fderiv_fderiv_apply_eq_zero⟩

/-- **At a birth–death point, having only birth–death degeneracies is transversality.** If `x` is a
birth–death point of `f t` and the family is jointly `C³` at `(t, x)`, then `f` has only
birth–death degeneracies at `(t, x)` exactly when it passes transversally through `x` at `t`. -/
theorem IsBirthDeathPoint.hasBirthDeathCriticalPointsOn_singleton_iff [FiniteDimensional ℝ E]
    (h : IsBirthDeathPoint (f t) x) (hf : ContDiffAt ℝ 3 (uncurry f) (t, x)) :
    HasBirthDeathCriticalPointsOn f {(t, x)} ↔ IsTransverseBirthDeath f t x := by
  rw [hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero hf h.fderiv_eq_zero]
  exact ⟨fun H ↦ (H.resolve_left h.not_isNondegenerateCriticalPoint).2, fun H ↦ Or.inr ⟨h, H⟩⟩

/-- **The degeneracies of a family with only birth–death degeneracies.** If `f` has only
birth–death degeneracies on `s` and is jointly `C³` at the points of `s`, then at each `(t, x) ∈ s`
with `x` a critical point of `f t`, the critical point is nondegenerate or a birth–death point of
`f t` through which the family passes transversally. -/
theorem HasBirthDeathCriticalPointsOn.isNondegenerateCriticalPoint_or [FiniteDimensional ℝ E]
    {s : Set (ℝ × E)} (h : HasBirthDeathCriticalPointsOn f s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 3 (uncurry f) z) {z : ℝ × E} (hz : z ∈ s)
    (hc : fderiv ℝ (f z.1) z.2 = 0) :
    IsNondegenerateCriticalPoint (f z.1) z.2 ∨
      IsBirthDeathPoint (f z.1) z.2 ∧ IsTransverseBirthDeath f z.1 z.2 :=
  (hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero (hf z hz) hc).1
    (h.mono (singleton_subset_iff.2 hz))

end Family

/-! ### The birth–death model -/

/-- The family `x³ / 3 - s x` has only birth–death degeneracies at `(0, 0)`: it is transverse
there, and its third derivative there is `2`. -/
theorem hasBirthDeathCriticalPointsOn_birthDeathPotential :
    HasBirthDeathCriticalPointsOn birthDeathPotential {(0, 0)} := by
  simp only [hasBirthDeathCriticalPointsOn_iff, mem_singleton_iff, forall_eq]
  refine fun _ ↦ ⟨surjective_fderiv_fderiv_birthDeathPotential, fun v _ hv ↦ ?_⟩
  rw [fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_three_birthDeathPotential,
    smul_eq_mul] at hv
  simpa using hv

/-- The Hessian of the model `x³ / 3` at its birth–death point `0` vanishes. -/
theorem fderiv_fderiv_birthDeathPotential_zero_zero :
    fderiv ℝ (fderiv ℝ (birthDeathPotential 0)) 0 = 0 := by
  ext
  rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_two_birthDeathPotential]
  simp

/-- **The model `x³ / 3` has a birth–death point at `0`**, through which the family
`x³ / 3 - s x` passes transversally at `s = 0`. -/
private theorem isBirthDeathPoint_birthDeathPotential_zero_and_isTransverseBirthDeath :
    IsBirthDeathPoint (birthDeathPotential 0) 0 ∧
      IsTransverseBirthDeath birthDeathPotential 0 0 :=
  ((hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero
    contDiff_birthDeathPotential_uncurry.contDiffAt
    (by simp)).1
    hasBirthDeathCriticalPointsOn_birthDeathPotential).resolve_left
    not_isNondegenerateCriticalPoint_birthDeathPotential_zero

/-- **The model `x³ / 3` has a birth–death point at `0`.** Its Hessian there vanishes, so its
kernel is the whole line, and its third derivative is `2`. -/
theorem isBirthDeathPoint_birthDeathPotential_zero :
    IsBirthDeathPoint (birthDeathPotential 0) 0 :=
  isBirthDeathPoint_birthDeathPotential_zero_and_isTransverseBirthDeath.1

/-- The family `x³ / 3 - s x` passes transversally through the birth–death point `0` of `x³ / 3`
at `s = 0`: the parameter derivative of its differential is `-1`. -/
theorem isTransverseBirthDeath_birthDeathPotential :
    IsTransverseBirthDeath birthDeathPotential 0 0 :=
  isBirthDeathPoint_birthDeathPotential_zero_and_isTransverseBirthDeath.2

/-- The constant family `x³ / 3` does not pass transversally through its birth–death point `0`:
the parameter derivative of its differential vanishes. -/
theorem not_isTransverseBirthDeath_birthDeathPotential_zero :
    ¬ IsTransverseBirthDeath (fun _ ↦ birthDeathPotential 0) 0 0 := fun htr ↦ by
  have hf : ContDiffAt ℝ 3 (uncurry fun _ : ℝ ↦ birthDeathPotential 0) (0, 0) :=
    ((contDiff_birthDeathPotential 0).comp contDiff_snd).contDiffAt
  have hc : fderiv ℝ (birthDeathPotential 0) 0 = 0 := by
    simp
  have h := (hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero hf hc).2
    (Or.inr ⟨isBirthDeathPoint_birthDeathPotential_zero, htr⟩)
  exact not_surjective_fderiv_fderiv_birthDeathPotential_zero
    (hasBirthDeathCriticalPointsOn_iff.1 h (mem_singleton _) hc).1

end TauCeti
