/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Forms invariant under the transvections of an alternating form

For an alternating bilinear form `ω` and a vector `v`, the transvection `x ↦ x + ω v x • v`
(Mathlib's `LinearMap.transvection (ω v) v`) preserves `ω`
(`LinearMap.BilinForm.IsAlt.isIsometry_transvection`). When `ω` is left-separating over a field,
these transvections already pin down `ω` up to a scalar: every bilinear form they preserve is a
multiple of `ω` (`LinearMap.BilinForm.exists_eq_smul_of_forall_isIsometry_transvection`).
In particular, the invariant bilinear forms of a symplectic group on its standard representation
are spanned by the symplectic form; this span is a line when the representation is nonzero. An
endomorphism commuting with these transvections is a scalar
(`LinearMap.BilinForm.exists_eq_smul_one_of_forall_commute_transvection`), so the commutant of a
symplectic group on its standard representation consists of scalars.

## Main results

* `LinearMap.BilinForm.IsAlt.isIsometry_transvection`: the transvections
  `x ↦ x + (r * ω v x) • v` are isometries of an alternating form `ω`.
* `LinearMap.BilinForm.exists_eq_smul_of_isIsometry_transvection`: conversely, over a field, a
  transvection `x ↦ x + f x • u` preserving a bilinear form `ω` with `ω u ≠ 0` has
  `f = r • ω u` for some scalar `r`.
* `LinearMap.BilinForm.exists_eq_smul_of_forall_isIsometry_transvection`: a bilinear form
  preserved by all of them is a scalar multiple of `ω`, when `ω` is left-separating.
* `LinearMap.BilinForm.exists_eq_smul_one_of_forall_commute_transvection`: an endomorphism
  commuting with all of them is a scalar, when `ω` is left-separating.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §§3–5.
-/

public section

open TauCeti.BilinForm

namespace LinearMap.BilinForm

/-- **Symplectic transvections are isometries.** For an alternating form `ω`, a vector `v` and a
scalar `r`, the transvection `x ↦ x + (r * ω v x) • v` preserves `ω`. -/
theorem IsAlt.isIsometry_transvection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (hω : ω.IsAlt) (v : M) (r : R) :
    IsIsometry ω (LinearMap.transvection (r • ω v) v) := by
  refine isIsometry_iff.mpr fun x y => ?_
  have hxv := hω.neg_eq x v
  simp only [LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hω.self_eq_zero, smul_eq_mul, ← hxv]
  ring

/-- **Isometric transvections are symplectic.** Over a field, if the transvection
`x ↦ x + f x • u` preserves a bilinear form `ω` and `ω u ≠ 0`, then `f = r • ω u` for some
scalar `r`. -/
theorem exists_eq_smul_of_isIsometry_transvection {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ω : LinearMap.BilinForm K V} {f : Module.Dual K V} {u : V} (hωu : ω u ≠ 0)
    (hg : IsIsometry ω (LinearMap.transvection f u)) : ∃ r : K, f = r • ω u := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  -- Preservation on a vector fixed by the transvection gives `ker f ≤ ker (ω u)`.
  have hker : LinearMap.ker f ≤ LinearMap.ker (ω u) := fun x hx => by
    have h := isIsometry_iff.mp hg z x
    simp only [LinearMap.transvection.apply, LinearMap.mem_ker.mp hx, zero_smul, add_zero,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hz
  -- Mathlib's kernel criterion: `ω u` lies in the span of `f`.
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <| by
    simpa using mem_span_of_iInf_ker_le_ker (ι := Unit) (L := fun _ => f) (by simpa using hker)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hωu (by rw [← hc, zero_smul])
  exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- **Transvections determine a form up to a scalar.** Over a field, a bilinear form `B` preserved
by every map `x ↦ x + ω v x • v` attached to a left-separating form `ω` is a scalar multiple of
`ω`. When `ω` is alternating these maps are its transvections, which preserve `ω`
(`LinearMap.BilinForm.IsAlt.isIsometry_transvection`). -/
theorem exists_eq_smul_of_forall_isIsometry_transvection {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ω B : LinearMap.BilinForm K V} (hsep : ω.SeparatingLeft)
    (hB : ∀ v, IsIsometry B (LinearMap.transvection (ω v) v)) :
    ∃ c : K, B = c • ω := by
  have hinj : Function.Injective ω :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep)
  -- Expanding the invariance of `B` under the transvection along `v` at a vector `x` with
  -- `ω v x = 1` shows that `B v` is a multiple of `ω v`.
  have hline : ∀ v, ∃ μ : K, B v = ω (μ • v) := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    obtain ⟨x, hx⟩ : ∃ x, ω v x = 1 := by
      obtain ⟨y, hy⟩ : ∃ y, ω v y ≠ 0 := by
        by_contra! h
        exact hv (hsep v h)
      exact ⟨(ω v y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
    refine ⟨-(B x v + B v v), LinearMap.ext fun z => ?_⟩
    have h := isIsometry_iff.mp (hB v) x z
    simp only [LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hx, one_smul] at h ⊢
    linear_combination h
  -- `B` factors through `ω` as `B v = ω (T v)`, and `T v` is a multiple of `v` for every `v`.
  have hmem : ∀ v, B v ∈ LinearMap.range ω := fun v =>
    let ⟨μ, hμ⟩ := hline v
    ⟨μ • v, hμ.symm⟩
  let e := LinearEquiv.ofInjective ω hinj
  let T : V →ₗ[K] V := e.symm.toLinearMap ∘ₗ B.codRestrict _ hmem
  have hT : ∀ v, ω (T v) = B v := fun v => by
    rw [← LinearEquiv.ofInjective_apply ω (h := hinj)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨B v, hmem v⟩)
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := T) fun v => by
    obtain ⟨μ, hμ⟩ := hline v
    have hTv : T v = μ • v := hinj (by rw [hT, hμ])
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨μ, -1, by rw [hTv, neg_one_smul, add_neg_cancel], by simp⟩
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  rw [← hT, hc, LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearMap.smul_apply]

/-- **The commutant of the transvections consists of scalars.** Over a field, an endomorphism that
commutes with every map `x ↦ x + ω v x • v` attached to a left-separating form `ω` is a scalar.
When `ω` is alternating these maps are its transvections, which preserve `ω`
(`LinearMap.BilinForm.IsAlt.isIsometry_transvection`). -/
theorem exists_eq_smul_one_of_forall_commute_transvection {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V} (hsep : ω.SeparatingLeft)
    {A : V →ₗ[K] V} (hA : ∀ v, Commute (LinearMap.transvection (ω v) v) A) :
    ∃ c : K, A = c • 1 := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v ↦ ?_
  by_cases hv : v = 0
  · exact fun h ↦ h.ne_zero 0 hv
  obtain ⟨y, hy⟩ : ∃ y, ω v y ≠ 0 := by
    by_contra! h
    exact hv (hsep v h)
  -- Evaluating the commutation at `y` shows that `A v` is a multiple of `v`.
  have h : ω v (A y) • v = ω v y • A v := by
    simpa [mul_apply_eq_comp, LinearMap.transvection.apply] using
      LinearMap.congr_fun (hA v).eq y
  rw [LinearIndependent.pair_iff]
  exact fun hli ↦ hy (neg_eq_zero.mp (hli (ω v (A y)) (-ω v y) (by rw [h, neg_smul,
    add_neg_cancel])).2)

end LinearMap.BilinForm
