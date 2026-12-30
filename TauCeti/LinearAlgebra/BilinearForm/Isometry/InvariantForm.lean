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
(`LinearMap.BilinForm.IsAlt.isIsometry_transvection`). Over a commutative ring, if `ω x y = 1`
for some `x, y`, the bilinear forms preserved by all these transvections are exactly the
multiples of `ω`. The module need not be free and `ω` may be degenerate. Over a field, the
forward implication also holds for any left-separating form, without alternation or a dimension
bound.

## Main results

* `TauCeti.BilinForm.IsIsometry.smul_apply_eq_smul_of_transvection`: over a commutative ring,
  if `T = LinearMap.transvection f v` preserves `B`, then `f x • B v = -B (T x) v • f`.
* `LinearMap.BilinForm.IsAlt.isIsometry_transvection`: the transvections
  `x ↦ x + (r * ω v x) • v` are isometries of an alternating form `ω`.
* `LinearMap.BilinForm.IsAlt.forall_isIsometry_transvection_iff_of_apply_eq_one`: if `ω` takes
  the value `1`, invariance under the transvections with `r = 1` characterizes multiples of `ω`.
* `LinearMap.BilinForm.IsAlt.forall_isIsometry_transvection_iff_of_surjective`: the same
  criterion when `ω` maps a free module onto its dual, including the zero module.
* `LinearMap.BilinForm.exists_eq_smul_of_isIsometry_transvection`: conversely, over a field, a
  transvection `x ↦ x + f x • u` preserving a bilinear form `ω` with `ω u ≠ 0` has
  `f = r • ω u` for some scalar `r`.
* `LinearMap.BilinForm.exists_eq_smul_of_forall_isIsometry_transvection`: over a field, a
  bilinear form preserved by all of them is a scalar multiple of `ω` when `ω` is left-separating.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §§3–5.
-/

public section

open TauCeti.BilinForm

/-- If `T : y ↦ y + f y • v` preserves `B`, expanding `B (T x) (T y) = B x y` relates `B v`
to `f`. In particular, `B v` is a multiple of `f` whenever `f` takes the value `1`. -/
theorem TauCeti.BilinForm.IsIsometry.smul_apply_eq_smul_of_transvection
    {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {B : LinearMap.BilinForm R M} {f : Module.Dual R M} {v : M}
    (hB : IsIsometry B (LinearMap.transvection f v)) (x : M) :
    f x • B v = -B (LinearMap.transvection f v x) v • f := by
  refine LinearMap.ext fun y => ?_
  have h := hB.apply x y
  simp only [LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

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

/-- If an alternating form `ω` takes the value `1` on a single pair of vectors, the transvections
`z ↦ z + ω v z • v` preserve `B` exactly when `B` is a scalar multiple of `ω`. This holds even
for a degenerate form on a nonfree module. -/
theorem IsAlt.forall_isIsometry_transvection_iff_of_apply_eq_one {R M : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] {ω B : LinearMap.BilinForm R M} (hω : ω.IsAlt)
    {x y : M} (hxy : ω x y = 1) :
    (∀ v, IsIsometry B (LinearMap.transvection (ω v) v)) ↔ ∃ c : R, B = c • ω := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  constructor
  · intro hB
    have hrow {v w : M} (hw : ω v w = 1) : B v = -B w v • ω v := by
      -- The transvection sends `w - v` to `w`.
      have hw' : ω v (w - v) = 1 := by rw [map_sub, hw, hω.self_eq_zero, sub_zero]
      simpa only [LinearMap.transvection.apply, hw', one_smul, sub_add_cancel] using
        (hB v).smul_apply_eq_smul_of_transvection (w - v)
    -- The fiber of `ω x` over `1` spans the module, and every vector in it pairs to `1` with `-x`.
    have hspan : Submodule.span R (ω x ⁻¹' {1}) = ⊤ := by
      have hr : ({1} : Set R) ⊆ LinearMap.range (ω x) := Set.singleton_subset_iff.mpr ⟨y, hxy⟩
      have hone : Submodule.span R {(1 : R)} = ⊤ := Ideal.span_singleton_one
      rw [Submodule.span_preimage_eq (Set.singleton_nonempty _) hr, hone, Submodule.comap_top]
    refine ⟨-B y x, LinearMap.ext_on hspan fun v hv => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv
    have hc : B x v = -B y x := by
      rw [hrow hxy, LinearMap.smul_apply, hv, smul_eq_mul, mul_one]
    have hi : ω v (-x) = 1 := by rw [map_neg, hω.neg_eq, hv]
    rw [hrow hi, LinearMap.map_neg₂, neg_neg, hc, LinearMap.smul_apply]
  · rintro ⟨c, rfl⟩ v
    have hv : IsIsometry ω (LinearMap.transvection (ω v) v) := by
      simpa only [one_smul] using hω.isIsometry_transvection v 1
    refine isIsometry_iff.mpr fun u w => ?_
    simp only [LinearMap.smul_apply, hv.apply u w]

/-- On a free module, if the alternating form `ω` maps onto the dual, its transvections preserve
exactly the multiples of `ω`. This includes the empty basis, when every bilinear form is zero. -/
theorem IsAlt.forall_isIsometry_transvection_iff_of_surjective {R M : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] {ω B : LinearMap.BilinForm R M}
    (hω : ω.IsAlt) (hsurj : Function.Surjective ω) :
    (∀ v, IsIsometry B (LinearMap.transvection (ω v) v)) ↔ ∃ c : R, B = c • ω := by
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis R M
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · exact ⟨fun _ => ⟨0, b.ext fun i => isEmptyElim i⟩,
      fun _ _ => isIsometry_iff_comp.mpr (b.ext fun i => isEmptyElim i)⟩
  obtain ⟨x, hx⟩ := hsurj b.sumCoords
  have hxi : ω x (b i) = 1 := by rw [hx, b.sumCoords_self_apply]
  exact hω.forall_isIsometry_transvection_iff_of_apply_eq_one hxi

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
theorem exists_eq_smul_of_forall_isIsometry_transvection {K V : Type*} [Field K]
    [AddCommMonoid V] [Module K V] {ω B : LinearMap.BilinForm K V} (hsep : ω.SeparatingLeft)
    (hB : ∀ v, IsIsometry B (LinearMap.transvection (ω v) v)) :
    ∃ c : K, B = c • ω := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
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
    refine ⟨-B (x + v) v, ?_⟩
    simpa only [LinearMap.transvection.apply, hx, one_smul, map_smul] using
      (hB v).smul_apply_eq_smul_of_transvection x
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

end LinearMap.BilinForm
