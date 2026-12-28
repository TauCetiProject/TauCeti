/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.RationalParabolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Splitting
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.IsotropicSplitting
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Covering

/-!
# The rational unipotent elements of a splitting are cocompact

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames, and `D` a rational
isotropic splitting of `V` over `V₀` along `p`, with adelic unipotent elements `n(c, b)`
(`TauCeti.IsotropicSplitting.adelicUnipotent`). The continuity of the unipotent elements, centre
elements and line shifts is established here, and cocompactness of the rational unipotent elements
(`TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`) and of the rational
parabolic subgroup
(`TauCeti.IsotropicSplitting.exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ`) are
derived from the general cocompactness of rational points in the unipotent radical of any rational
isotropic matrix
(`FramedHermitianSpace.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ`).

## Main results

* `TauCeti.IsotropicSplitting.continuous_adelicUnipotent`: the adelic unipotent element `n(c, b)`
  depends continuously on the adelic matrices `(c, b)`;
  `TauCeti.IsotropicSplitting.continuous_adelicCenter`: so does the centre element `z_D(M)`;
  `TauCeti.IsotropicSplitting.continuous_adelicLineShift`: so does the line shift `n_u(a)`.
* `TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`: the rational unipotent
  elements are cocompact in the unipotent radical.
* `TauCeti.IsotropicSplitting.exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ`: there is
  a compact `C ⊆ N` with `(P_D(E) ∩ N) C = N`.

## Attribution

Ported from `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-! ### Continuity of the adelic unipotent elements -/

/-- The adelic unipotent element `n(c, b)` depends continuously on the adelic matrices `(c, b)`. -/
@[fun_prop]
theorem continuous_adelicUnipotent :
    Continuous fun x : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
        (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ↦ D.adelicUnipotent hj x.1 x.2 := by
  -- In each component, `adelicUnipotent` is the unipotent element of the base-changed splitting.
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _ <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd] <;> fun_prop

/-- `z_D(M)` depends continuously on `M`. -/
@[fun_prop]
theorem continuous_adelicCenter : Continuous D.adelicCenter := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _ <;>
    refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
    simp only [Function.comp_def, adelicCenter_fst, adelicCenter_snd, ← Subgroup.coe_inv,
      shear_inv, val_shear] <;>
    fun_prop

/-- The line shift `n_u(a)` depends continuously on the adelic row `a`. -/
@[fun_prop]
theorem continuous_adelicLineShift (u : Matrix n₀ Unit E) : Continuous (D.adelicLineShift hj u) :=
  ((D.continuous_adelicUnipotent hj).comp
    ((((continuous_const.matrix_mul continuous_fst)).prodMk
      (continuous_const.matrix_mul continuous_snd)).prodMk continuous_const)).congr
    fun a ↦ (D.adelicLineShift_def hj u a).symm

/-! ### Cocompactness of the rational unipotent elements -/

/-- **The rational unipotent elements are cocompact.** For a rational splitting `D` of `V` over
`V₀`, there is a compact set `K ⊆ G(s)` such that for every adelic unipotent element `n(c, b)`
some adelic unipotent element `n(y, z)` that is a rational point of `V` has
`n(y, z) n(c, b) ∈ K`. -/
theorem exists_isCompact_adelicUnipotent_mul_mem :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧
      ∀ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
        (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
        ∃ (y : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
          (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
          D.adelicUnipotent hj y z ∈ V.rationalPoints ∧
            D.adelicUnipotent hj y z * D.adelicUnipotent hj c b ∈ K := by
  have h :=
    V.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ D.gram_kk
  rw [← D.adelicK_eq] at h
  obtain ⟨C, hC, h_univ⟩ := h
  refine ⟨Subtype.val '' C, hC.image continuous_subtypeVal, fun c b ↦ ?_⟩
  let u : adelicUnipotentRadical s D.adelicK :=
    ⟨D.adelicUnipotent hj c b, D.adelicUnipotent_mem_adelicUnipotentRadical hj c b⟩
  obtain ⟨γ, hγ, k, hk, hγk⟩ := Set.mem_mul.1 (h_univ.symm.subset (Set.mem_univ u))
  obtain ⟨y, z, hyz⟩ := (D.mem_adelicUnipotentRadical_adelicK_iff hj).1 (γ⁻¹ : _).property
  refine ⟨y, z, hyz ▸ inv_mem (Subgroup.mem_subgroupOf.1 hγ), k, hk, ?_⟩
  rw [hyz]
  change (k : adelicUnitaryGroup E s) = (γ⁻¹ : adelicUnipotentRadical s D.adelicK) * u
  rw [← Subgroup.coe_mul, ← hγk, inv_mul_cancel_left]

/-- **The rational parabolic subgroup is cocompact in the unipotent radical**: there is a compact
set `C ⊆ N` with `(P_D(E) ∩ N) C = N`. -/
theorem exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ :
    ∃ C : Set (adelicUnipotentRadical s D.adelicK), IsCompact C ∧
      (D.rationalParabolic.subgroupOf (adelicUnipotentRadical s D.adelicK) :
        Set (adelicUnipotentRadical s D.adelicK)) * C = Set.univ := by
  have h :=
    V.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ D.gram_kk
  rw [← D.adelicK_eq] at h
  obtain ⟨C, hC, h_univ⟩ := h
  refine ⟨C, hC, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := Set.mem_mul.1 (h_univ.symm.subset (Set.mem_univ x))
  exact Set.mul_mem_mul (D.rationalPoints_inf_adelicUnipotentRadical_le_rationalParabolic
    ⟨hγ, γ.property⟩) hy

end TauCeti.IsotropicSplitting
