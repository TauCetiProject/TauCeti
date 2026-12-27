/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.IntegralHom

/-!
# The lattice criterion for integral homomorphisms from a free monoid

Let `σ` be a toric cone for an integral lattice `N`, with dual semigroup `P`, and let
`θ : ℕ^(ι) → P` be a homomorphism from a free commutative monoid with coordinate characters
`tⱼ = θ eⱼ`. Its dual map `σ → ℝ^ι≥0`, `x ↦ (tⱼ x)ⱼ` (`TauCeti.Toric.dualConeMap`), restricts on
lattice points to the additive map `N → ℤ^ι`, `n ↦ (tⱼ n)ⱼ`
(`TauCeti.Toric.dualLatticeMap`).

When `θ` is integral, the dual map sends every face of `σ` onto a face of the nonnegative orthant
(`TauCeti.Toric.isIntegral_iff_forall_isFaceOf_map_dualConeMap`). This file proves the lattice
criterion: for integral `θ`, the following are equivalent.

* Every primitive ray generator `v` of `σ` has `tⱼ v ≤ 1` for every `j`; since `tⱼ v ≥ 0`, this
  says `tⱼ v ∈ {0, 1}`.
* For every face `τ` of `σ`, the lattice map sends the sublattice `N_τ = N ∩ span τ` onto the
  lattice `ℤ^ι ∩ span τ'` of the image face `τ'`.

These are the two combinatorial conditions in the criterion of Abramovich and Karu for the fibres
of `Spec K[P] → Spec K[ℕ^ι]` to be reduced; the algebraic condition on fibres is not treated here.
For example `t = x² y`, the map `ℕ → ℕ²`, `1 ↦ (2, 1)`, is integral but fails the criterion at
the ray dual to `x`, where `t` takes the value `2`, and the fibre `x² y = 0` is not reduced along
`x = 0`; whereas `t₁ = x₁ x₂`, `t₂ = x₃ x₄` satisfies it.

The image of `N_τ` always lies in the lattice of the image cone, for any cone and any `θ`
(`TauCeti.Toric.map_coneSublattice_le`), so the content of the criterion is the reverse
inclusion. Integrality is needed in both directions. For the regular
cone `ℝ³≥0` with `t₁ = x₁ x₃`, `t₂ = x₁ x₂` and `t₃ = x₂ x₃`, every value at a primitive ray
generator is `0` or `1`, but the images of the basis vectors span a sublattice of index `2` in
`ℤ³`. For the half-line with `t₁ = x²` and `t₂ = x³`, the image `ℤ (2, 3)` is the whole lattice
of its span, although `t₂` takes the value `3`.

## Main declarations

* `TauCeti.Toric.dualLatticeMap`: the additive map `N → ℤ^ι` dual to `θ`.
* `TauCeti.Toric.dualConeMap_apply_eq_compLeft_dualLatticeMap`: on lattice points, the real map
  dual to `θ` is the lattice map followed by the inclusion `ℤ^ι → ℝ^ι`.
* `TauCeti.Toric.forall_apply_primitiveGenerator_le_one_iff_forall_map_coneSublattice_eq`: the
  lattice criterion for an integral `θ`.

## References

* D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), Lemma 5.2 and its proof.
-/

public section

namespace TauCeti.Toric

open Finsupp

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V} {hi : IsIntegralLattice i}

/-- The additive map `N → ℤ^ι` whose coordinates are the coordinate characters `θ eⱼ`. It is the
integral form of the map `dualConeMap θ` dual to `θ`, sending the lattice `N` of `σ` to the lattice
`ℤ^ι` of the nonnegative orthant. -/
noncomputable def dualLatticeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) : N →+ ι → ℤ :=
  AddMonoidHom.pi fun j ↦ (θ (single j 1) : N →+ ℤ)

@[simp]
theorem dualLatticeMap_apply (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (n : N) (j : ι) :
    dualLatticeMap θ n j = (θ (single j 1) : N →+ ℤ) n :=
  (rfl)

/-- On lattice points, the real map dual to `θ` is the lattice map dual to `θ` followed by the
inclusion `ℤ^ι → ℝ^ι`. -/
theorem dualConeMap_apply_eq_compLeft_dualLatticeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ)
    (n : N) :
    dualConeMap θ (i n) = (Int.castAddHom ℝ).compLeft ι (dualLatticeMap θ n) := by
  ext j
  simp

variable (hσ : IsToricCone i σ)

include hσ in
/-- If `θ` is integral and its coordinate characters take values at most `1` at every primitive
ray generator, then every integral vector in the span of the image of a face `F` comes from a
lattice vector in the span of `F`. The image vanishes outside the finite set `S` of coordinates
positive at a primitive ray generator of `F`, and for `j ∈ S` such a generator maps to `eⱼ`. -/
private theorem coneSublattice_map_le_map_coneSublattice
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} (hθ : θ.IsIntegral)
    (h : ∀ (ρ : ToricRay σ) (j : ι), (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) ≤ 1)
    (F : σ.Face) :
    coneSublattice ((Int.castAddHom ℝ).compLeft ι) (F.toPointedCone.map (dualConeMap θ)) ≤
      (coneSublattice i F.toPointedCone).map (dualLatticeMap θ) := by
  classical
  have hsub := (isIntegral_iff_forall_toricRay_subsingleton hσ θ).1 hθ
  have := ToricRay.finite_of_fg hσ.fg
  -- The coordinates that are positive at some primitive ray generator lying in `F`.
  set S := {j | ∃ ρ : ToricRay σ, i (primitiveGenerator hi hσ ρ) ∈ F ∧
    0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}
  have hSfin : S.Finite := (Set.finite_iUnion fun ρ ↦ (hsub ρ).finite).subset
    fun j ⟨ρ, _, hj⟩ ↦ Set.mem_iUnion.2 ⟨ρ, hj⟩
  -- Every coordinate vector `eⱼ` with `j ∈ S` is the image of a primitive ray generator of `F`.
  have hsingle (j : ι) (hj : j ∈ S) :
      Pi.single j 1 ∈ (coneSublattice i F.toPointedCone).map (dualLatticeMap θ) := by
    obtain ⟨ρ, hρF, hpos⟩ := hj
    refine ⟨primitiveGenerator hi hσ ρ, mem_coneSublattice.2 (Submodule.subset_span hρF),
      funext fun k ↦ ?_⟩
    by_cases hk : k = j
    · subst hk
      simpa using le_antisymm (h ρ k) hpos
    · simp [hk, apply_primitiveGenerator_eq_zero_of_subsingleton hσ (hsub ρ) hpos hk]
  intro z hz
  rw [mem_coneSublattice] at hz
  -- Every vector in the span of the image of `F` vanishes outside `S`.
  have hzS (j : ι) (hj : j ∉ S) : z j = 0 := by
    have hle : Submodule.span ℝ ((F.toPointedCone.map (dualConeMap θ) :
        PointedCone ℝ (ι → ℝ)) : Set (ι → ℝ)) ≤ LinearMap.ker (LinearMap.proj j) := by
      rw [Submodule.span_le]
      intro w hw
      obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hw
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, dualConeMap_apply]
      exact (hσ.realCharacter_eq_zero_on_face_iff hi F _).2 (fun ρ hρF ↦ le_antisymm
        (not_lt.1 fun hpos ↦ hj ⟨ρ, hρF, hpos⟩) (apply_primitiveGenerator_nonneg hi hσ ρ _)) y hy
    simpa using hle hz
  have hsum : z = ∑ j ∈ hSfin.toFinset, z j • Pi.single j 1 := by
    ext k
    by_cases hk : k ∈ S <;> simp [Finset.sum_apply, Pi.single_apply, hk, hzS]
  rw [hsum]
  exact AddSubgroup.sum_mem _ fun j hj ↦
    AddSubgroup.zsmul_mem _ (hsingle j (hSfin.mem_toFinset.1 hj)) _

include hσ in
/-- If `θ` is integral and the lattice map dual to `θ` sends the sublattice of a ray `ρ` onto the
lattice of the image of `ρ`, then every coordinate character takes a value at most `1` at the
primitive generator `v` of `ρ`. If `c = (θ eⱼ) v` is positive, integrality makes `v` map to
`c eⱼ`, so `eⱼ` lies in the lattice of the image of `ρ`; it is then the image of some `k • v`,
which forces `k * c = 1`. -/
private theorem apply_primitiveGenerator_le_one_of_le_map_coneSublattice
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} (hθ : θ.IsIntegral) (ρ : ToricRay σ)
    (h : coneSublattice ((Int.castAddHom ℝ).compLeft ι) (ρ.toPointedCone.map (dualConeMap θ)) ≤
      (coneSublattice i ρ.toPointedCone).map (dualLatticeMap θ)) (j : ι) :
    (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) ≤ 1 := by
  classical
  rcases (apply_primitiveGenerator_nonneg hi hσ ρ (θ (single j 1))).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact zero_le_one
  -- By integrality, every other coordinate character vanishes at the generator.
  have hzero (k : ι) (hk : k ≠ j) :
      (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
    apply_primitiveGenerator_eq_zero_of_subsingleton hσ
      ((isIntegral_iff_forall_toricRay_subsingleton hσ θ).1 hθ ρ) hpos hk
  set v := primitiveGenerator hi hσ ρ with hv
  set c := (θ (single j 1) : N →+ ℤ) v
  have hvρ : i v ∈ ρ := primitiveGenerator_mem hi hσ ρ
  -- So `v` maps to `c eⱼ`.
  have hvmap : dualLatticeMap θ v = c • Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [c]
    · simp [hk, hzero k hk]
  -- So `eⱼ = c⁻¹ • θ^* v` lies in the lattice of the image of `ρ`.
  have hej : Pi.single j 1 ∈
      coneSublattice ((Int.castAddHom ℝ).compLeft ι) (ρ.toPointedCone.map (dualConeMap θ)) := by
    have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have heq : (Int.castAddHom ℝ).compLeft ι (Pi.single j 1) =
        (c : ℝ)⁻¹ • dualConeMap θ (i v) := by
      rw [dualConeMap_apply_eq_compLeft_dualLatticeMap, hvmap]
      ext k
      by_cases hk : k = j
      · subst hk
        simp [hc0]
      · simp [hk]
    rw [mem_coneSublattice, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i v, hvρ, rfl⟩)
  -- A lattice vector `x = k • v` on the line of `ρ` maps to `eⱼ`, so `k * c = 1`.
  obtain ⟨x, hx, hxj⟩ := h hej
  rw [(isPrimitiveGenerator_primitiveGenerator hi hσ ρ).coneSublattice_eq_zmultiples hi,
    ← hv] at hx
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (SetLike.mem_coe.1 hx)
  have hkc := congrFun hxj j
  rw [map_zsmul, Pi.smul_apply, dualLatticeMap_apply, Pi.single_eq_same, smul_eq_mul] at hkc
  exact (Int.eq_one_of_mul_eq_one_left hpos.le hkc).le

include hσ in
/-- **The lattice criterion.** For an integral homomorphism `θ` from the free commutative monoid
on `ι` into the dual semigroup of a toric cone `σ`, the coordinate characters `θ eⱼ` take values
at most `1` (equivalently, in `{0, 1}`) at the primitive generator of every ray of `σ` exactly
when, for every face `F` of `σ`, the lattice map dual to `θ` sends the sublattice of lattice
vectors in the span of `F` onto the lattice of integral vectors in the span of the image of `F`. -/
theorem forall_apply_primitiveGenerator_le_one_iff_forall_map_coneSublattice_eq
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} (hθ : θ.IsIntegral) :
    (∀ (ρ : ToricRay σ) (j : ι), (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) ≤ 1) ↔
      ∀ F : σ.Face, (coneSublattice i F.toPointedCone).map (dualLatticeMap θ) =
        coneSublattice ((Int.castAddHom ℝ).compLeft ι) (F.toPointedCone.map (dualConeMap θ)) :=
  ⟨fun h F ↦ le_antisymm (map_coneSublattice_le _ _
      (dualConeMap_apply_eq_compLeft_dualLatticeMap θ) _)
      (coneSublattice_map_le_map_coneSublattice hσ hθ h F),
    fun h ρ j ↦ apply_primitiveGenerator_le_one_of_le_map_coneSublattice hσ hθ ρ (h ρ.val).ge j⟩

end TauCeti.Toric
