/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import TauCeti.Analysis.Normed.Algebra.BCH.Local
import TauCeti.Geometry.Lie.Subgroup.Immersed.Units
import TauCeti.Geometry.Lie.Subgroup.LogProduct

/-!
# Products of two subgroups whose Lie algebras span

Let `R` be a finite-dimensional real normed algebra, `H` a closed subgroup of its units, and `K ≤ H`
and `L` subgroups. If the Lie algebra of `H` lies in the sum of those of `K` and `L`, then every
element of `H` near `1` is a product `k * l` with `k ∈ K` and `l ∈ L`
(`Subgroup.eventually_exists_mul_eq_of_linearLieSubalgebra_le_sup`). If moreover `K` is compact,
then `K * (L ⊓ H)` is open and closed in `H`, so it contains the identity component of `H`
(`Subgroup.exists_mul_eq_of_mem_ambientConnectedComponentOfOne`). Neither `L` nor, in the first
statement, `K` need be closed.

The sum need not be direct. The local statement is the inverse function theorem for
`(x, y) ↦ log (exp x * exp y)` on the product of the two Lie algebras, whose derivative at `0` is
`(x, y) ↦ x + y`, and whose values lie in the Lie algebra of `H`
(`TauCeti.eventually_log_exp_mul_exp_mem_linearLieSubalgebra`).

For `H = GL n ℝ`, `K` the orthogonal and `L` the upper triangular group this is the existence part
of the Iwasawa decomposition on the identity component.
-/

public section

open Set Filter Topology NormedSpace Pointwise

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {H K L : Subgroup Rˣ}

/-- The strict derivative at `0` of `(x, y) ↦ log (exp x * exp y)` is addition. -/
private theorem hasStrictFDerivAt_log_exp_mul_exp (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] :
    HasStrictFDerivAt (fun p : R × R ↦ log (exp p.1 * exp p.2))
      (.fst ℝ R R + .snd ℝ R R) (0, 0) := by
  set f := fun p : R × R ↦ log (exp p.1 * exp p.2)
  have hf := (analyticAt_localBCH_representative R ℝ).hasStrictFDerivAt
  have hl : (fderiv ℝ f (0, 0)).comp (.inl ℝ R R) = .id ℝ R := by
    refine (HasFDerivAt.comp (0 : R) (g := f) (f := ContinuousLinearMap.inl ℝ R R)
      hf.hasFDerivAt (ContinuousLinearMap.hasFDerivAt _)).unique
      ((hasFDerivAt_id (0 : R)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_log_exp R] with x hx
    simpa [f] using hx
  have hr : (fderiv ℝ f (0, 0)).comp (.inr ℝ R R) = .id ℝ R := by
    refine (HasFDerivAt.comp (0 : R) (g := f) (f := ContinuousLinearMap.inr ℝ R R)
      hf.hasFDerivAt (ContinuousLinearMap.hasFDerivAt _)).unique
      ((hasFDerivAt_id (0 : R)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_log_exp R] with x hx
    simpa [f] using hx
  convert hf using 1
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have h1 := DFunLike.congr_fun hl p.1
  have h2 := DFunLike.congr_fun hr p.2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] at h1 h2
  have h3 : fderiv ℝ f (0, 0) p = fderiv ℝ f (0, 0) (p.1, 0) + fderiv ℝ f (0, 0) (0, p.2) := by
    rw [← map_add]
    simp
  rw [h3, h1, h2]
  rfl

/-- If the Lie algebra of `H` is the sum of those of `K` and `L`, then `exp v` is a product `k * l`
with `k ∈ K` and `l ∈ L` for every small `v` in the Lie algebra of `H`. -/
private theorem eventually_exists_mul_eq_exp (hH : IsClosed (H : Set Rˣ)) (hKH : K ≤ H)
    (hLH : L ≤ H)
    (h : H.linearLieSubalgebra.toSubmodule ≤
      K.linearLieSubalgebra.toSubmodule ⊔ L.linearLieSubalgebra.toSubmodule) :
    ∀ᶠ v : H.linearLieSubalgebra.toSubmodule in 𝓝 0,
      ∃ k ∈ K, ∃ l ∈ L, ((k * l : Rˣ) : R) = exp (v : R) := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  set V := H.linearLieSubalgebra.toSubmodule
  set E := K.linearLieSubalgebra.toSubmodule
  set F := L.linearLieSubalgebra.toSubmodule
  have hEV : E ≤ V := linearLieSubalgebra_mono hKH
  have hFV : F ≤ V := linearLieSubalgebra_mono hLH
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hπV (v : R) (hv : v ∈ V) : (π v : R) = v :=
    congrArg Subtype.val (DFunLike.congr_fun hπ ⟨v, hv⟩)
  let f : R × R → R := fun p ↦ log (exp p.1 * exp p.2)
  let j : E × F →L[ℝ] R × R := E.subtypeL.prodMap F.subtypeL
  -- The logarithm of `exp x * exp y`, projected to the Lie algebra of `H`.
  let φ : E × F → V := fun p ↦ π.toContinuousLinearMap (f (j p))
  let D : E × F →L[ℝ] V :=
    (π.toContinuousLinearMap.comp (.fst ℝ R R + .snd ℝ R R)).comp j
  have hf : HasStrictFDerivAt f (.fst ℝ R R + .snd ℝ R R) (j 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_log_exp_mul_exp R
  have hφ : HasStrictFDerivAt φ D 0 :=
    (π.toContinuousLinearMap.hasStrictFDerivAt.comp _ hf).comp 0 j.hasStrictFDerivAt
  have hD : D.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v ↦ ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (h v.property)
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext ((congrArg (fun z ↦ (π z : R)) hxy).trans
      (hπV v v.property))⟩
  have hφ0 : φ 0 = 0 := by simp [φ, f, j]
  have hmap := hφ.map_nhds_eq_of_surj hD
  rw [hφ0] at hmap
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  have hexp : ∀ᶠ p : R × R in 𝓝 0, exp (f p) = exp p.1 * exp p.2 := by
    have h := localBCH_map_exp R
    rw [localBCH_def, Germ.map_coe, Germ.coe_eq] at h
    exact h
  have hgood := hj.eventually
    (hexp.and (TauCeti.eventually_log_exp_mul_exp_mem_linearLieSubalgebra R))
  rw [← hmap, eventually_map]
  filter_upwards [hgood] with p hp
  have hx := (mem_linearLieSubalgebra_iff_forall_expUnit K).1 p.1.property 1
  have hy := (mem_linearLieSubalgebra_iff_forall_expUnit L).1 p.2.property 1
  rw [one_smul] at hx hy
  refine ⟨_, hx, _, hy, ?_⟩
  have hV : f (j p) ∈ V := hp.2 H hH (hEV p.1.property) (hFV p.2.property)
  rw [Units.val_mul, TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  exact (hp.1.symm).trans (congrArg exp (hπV _ hV).symm)

/-- If the Lie algebra of `H` is the sum of those of a subgroup `K ≤ H` and of `L`, it is the sum
of those of `K` and `L ⊓ H`. -/
private theorem linearLieSubalgebra_le_sup_inf (hKH : K ≤ H)
    (h : H.linearLieSubalgebra.toSubmodule ≤
      K.linearLieSubalgebra.toSubmodule ⊔ L.linearLieSubalgebra.toSubmodule) :
    H.linearLieSubalgebra.toSubmodule ≤
      K.linearLieSubalgebra.toSubmodule ⊔ (L ⊓ H).linearLieSubalgebra.toSubmodule := by
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (h hv)
  refine Submodule.mem_sup.2 ⟨x, hx, y, ?_, rfl⟩
  have hyH : y ∈ H.linearLieSubalgebra := by
    simpa using sub_mem hv (linearLieSubalgebra_mono hKH hx)
  exact (mem_linearLieSubalgebra_iff_forall_expUnit _).2 fun t ↦
    mem_inf.2 ⟨(mem_linearLieSubalgebra_iff_forall_expUnit L).1 hy t,
      (mem_linearLieSubalgebra_iff_forall_expUnit H).1 hyH t⟩

/-- **The product of two subgroups whose Lie algebras span is a neighbourhood of `1`.** Let `H` be a
closed subgroup of the units of a finite-dimensional real normed algebra, and `K ≤ H` and `L`
subgroups. If the Lie algebra of `H` lies in the sum of those of `K` and `L`, then every element of
`H` near `1` is `k * l` with `k ∈ K` and `l ∈ L`. -/
theorem eventually_exists_mul_eq_of_linearLieSubalgebra_le_sup (hH : IsClosed (H : Set Rˣ))
    (hKH : K ≤ H) (h : H.linearLieSubalgebra.toSubmodule ≤
      K.linearLieSubalgebra.toSubmodule ⊔ L.linearLieSubalgebra.toSubmodule) :
    ∀ᶠ g : H in 𝓝 1, ∃ k ∈ K, ∃ l ∈ L, k * l = g := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  set V := H.linearLieSubalgebra.toSubmodule
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hπV (v : R) (hv : v ∈ V) : (π v : R) = v :=
    congrArg Subtype.val (DFunLike.congr_fun hπ ⟨v, hv⟩)
  -- Near `1`, elements of `H` are exponentials of small elements of the Lie algebra.
  have hlog : Tendsto (fun g : H ↦ π (log (g : Rˣ).val)) (𝓝 1) (𝓝 0) := by
    have h1 : Tendsto (fun g : H ↦ log (g : Rˣ).val) (𝓝 1) (𝓝 0) := by
      have h2 := (analyticAt_log_one ℝ R).continuousAt.tendsto.comp
        ((Units.continuous_val.comp continuous_subtypeVal).tendsto' (1 : H) 1 rfl)
      simpa [Function.comp_def] using h2
    exact (π.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero π)).comp h1
  have hexplog : ∀ᶠ g : H in 𝓝 1, exp (log (g : Rˣ).val) = (g : Rˣ).val :=
    ((Units.continuous_val.comp continuous_subtypeVal).tendsto' (1 : H) 1 rfl).eventually
      (eventually_exp_log R)
  filter_upwards [hlog.eventually (eventually_exists_mul_eq_exp hH hKH inf_le_right
      (linearLieSubalgebra_le_sup_inf hKH h)), hexplog,
    eventually_log_mem_linearLieAlgebra_of_isClosed hH] with g hg he hm
  obtain ⟨k, hk, l, hl, hkl⟩ := hg
  refine ⟨k, hk, l, (mem_inf.1 hl).1, Units.ext ?_⟩
  rw [hkl, hπV _ ((mem_linearLieSubalgebra_iff hH).2 hm), he]

/-- **The product of a compact subgroup and a subgroup whose Lie algebras span contains the identity
component.** Let `H` be a closed subgroup of the units of a finite-dimensional real normed algebra,
`K ≤ H` a compact subgroup and `L` a subgroup, such that the Lie algebra of `H` lies in the sum of
those of `K` and `L`. Then every element of the identity component of `H` is `k * l` with `k ∈ K`
and `l ∈ L`. -/
theorem exists_mul_eq_of_mem_ambientConnectedComponentOfOne (hH : IsClosed (H : Set Rˣ))
    (hK : IsCompact (K : Set Rˣ)) (hKH : K ≤ H) (h : H.linearLieSubalgebra.toSubmodule ≤
      K.linearLieSubalgebra.toSubmodule ⊔ L.linearLieSubalgebra.toSubmodule)
    {g : Rˣ} (hg : g ∈ H.ambientConnectedComponentOfOne) : ∃ k ∈ K, ∃ l ∈ L, k * l = g := by
  let S : Set H := {g | ∃ k ∈ K, ∃ l ∈ L ⊓ H, k * l = (g : Rˣ)}
  have hnhds : ∀ᶠ g : H in 𝓝 1, ∃ k ∈ K, ∃ l ∈ L ⊓ H, k * l = g :=
    eventually_exists_mul_eq_of_linearLieSubalgebra_le_sup hH hKH
      (linearLieSubalgebra_le_sup_inf hKH h)
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun g ⟨k, hk, l, hl, hkl⟩ ↦ ?_
    -- Translate the neighbourhood of `1` by `k` on the left and by `l` on the right.
    let k' : H := ⟨k, hKH hk⟩
    let l' : H := ⟨l, (mem_inf.1 hl).2⟩
    have ht : Tendsto (fun x : H ↦ k'⁻¹ * x * l'⁻¹) (𝓝 g) (𝓝 1) := by
      refine Continuous.tendsto' (by fun_prop) g 1 (Subtype.ext ?_)
      simp [k', l', ← hkl, mul_assoc]
    filter_upwards [ht.eventually hnhds] with x ⟨a, ha, b, hb, hab⟩
    refine ⟨k * a, K.mul_mem hk ha, b * l, mul_mem hb hl, ?_⟩
    have : k * (a * b) * l = x := by rw [hab]; simp [k', l', mul_assoc]
    rw [← this]
    simp only [mul_assoc]
  -- `S` is also `K` times the closure of `L ⊓ H`, so it is closed.
  have hSc : IsClosed S := by
    have hS : S = Subtype.val ⁻¹' ((K : Set Rˣ) * _root_.closure (L ⊓ H : Subgroup Rˣ)) := by
      ext g
      constructor
      · rintro ⟨k, hk, l, hl, hkl⟩
        exact ⟨k, hk, l, _root_.subset_closure hl, hkl⟩
      · rintro ⟨k, hk, l, hl, hkl⟩
        have hlH : l ∈ H := (closure_minimal (fun _ h ↦ (mem_inf.1 h).2) hH) hl
        -- Some `x ∈ L ⊓ H` is so close to `l` that `l * x⁻¹ = a * b` with `a ∈ K`, `b ∈ L ⊓ H`.
        obtain ⟨U, hU, hUS⟩ := (mem_nhds_induced _ _ _).1 hnhds
        have hc : Tendsto (fun x ↦ l * x⁻¹) (𝓝 l) (𝓝 1) :=
          Continuous.tendsto' (by fun_prop) l 1 (mul_inv_cancel l)
        obtain ⟨x, hxU, hx⟩ := mem_closure_iff_nhds.1 hl _ (hc hU)
        obtain ⟨a, ha, b, hb, hab⟩ := hUS
          (show (⟨l * x⁻¹, mul_mem hlH (inv_mem (mem_inf.1 hx).2)⟩ : H) ∈ _ from hxU)
        refine ⟨k * a, mul_mem hk ha, b * x, mul_mem hb hx, ?_⟩
        rw [mul_assoc, ← mul_assoc a, hab, inv_mul_cancel_right]
        exact hkl
    rw [hS]
    exact (IsClosed.mul_left_of_isCompact isClosed_closure hK).preimage continuous_subtypeVal
  obtain ⟨g', hg', rfl⟩ := mem_ambientConnectedComponentOfOne.1 hg
  have h1 : (1 : H) ∈ S := ⟨1, K.one_mem, 1, one_mem _, by simp⟩
  obtain ⟨k, hk, l, hl, hkl⟩ := (IsClopen.connectedComponent_subset ⟨hSc, hSo⟩ h1) hg'
  exact ⟨k, hk, l, (mem_inf.1 hl).1, hkl⟩

end Subgroup
