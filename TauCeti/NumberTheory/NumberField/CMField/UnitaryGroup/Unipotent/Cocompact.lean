/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.RationalParabolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Splitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.IsotropicSplitting
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# The rational unipotent elements of a splitting are cocompact

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames, and `D` a rational
isotropic splitting of `V` over `V₀` along `p`, with adelic unipotent elements `n(c, b)`
(`TauCeti.IsotropicSplitting.adelicUnipotent`). There is a compact set `K` in the adelic unitary
group `G(s)` such that every `n(c, b)` is moved into `K` by left multiplication with a rational
point `n(y, z)` of the unipotent radical
(`TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`). This is the cocompactness
of `E^{n₀ × p} × E^{p × p}` in the adelic matrices
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`), transported along the
group law `n(y, z) n(c, b) = n(y + c, z + j y* ε c + b)` and the continuity of the unipotent
elements (`TauCeti.IsotropicSplitting.continuous_unipotent`).

## Main results

* `TauCeti.IsotropicSplitting.continuous_adelicUnipotent`: the adelic unipotent element `n(c, b)`
  depends continuously on the adelic matrices `(c, b)`;
  `TauCeti.IsotropicSplitting.continuous_adelicCenter`: so does the centre element `z_D(M)`;
  `TauCeti.IsotropicSplitting.continuous_adelicLineShift`: so does the line shift `n_u(a)`.
* `TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`: the rational unipotent
  elements are cocompact in the unipotent radical.
* `TauCeti.IsotropicSplitting.exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ`: the same for
  the subgroup `N` of the unipotent elements (`TauCeti.adelicUnipotentRadical`): there is a compact
  `C ⊆ N` with `(Γ_V ∩ N) C = N`.
  `TauCeti.IsotropicSplitting.exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ`: the same
  for the rational parabolic subgroup `P_D(E)` in place of `Γ_V`.

## Attribution

Ported from `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descended from https://github.com/lsernau/grh-lean), where the adele
ring is a single ring and the compact sets come from a covolume-one lattice; here they come
entrywise from the compactness of `𝔸[E] / E`
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`).
`TauCeti.IsotropicSplitting.exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ` is adapted from
`New.Exchange.isCocompact_lineStabilizer_subgroupOf` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same repository and commit, where the splitting
is along one line.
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
  -- Move first `x₀ c`, then the second parameter of the product, into compact sets by matrices
  -- over `E`; `n(x₀⁻¹ γ, δ)` is a rational point for `γ`, `δ` over `E`.
  obtain ⟨C, hC, hcoverC⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E n₀ p
  obtain ⟨B, hB, hcoverB⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E p p
  let X₁ : Matrix n₀ n₀ (InfiniteAdeleRing E) := V₀.frame.1
  let X₂ : Matrix n₀ n₀ 𝔸ᶠ[E] := V₀.frame.2
  let φ (x : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
      (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])) : adelicUnitaryGroup E s :=
    D.adelicUnipotent hj (X₁⁻¹ * x.1.1, X₂⁻¹ * x.1.2) x.2
  have hφ : Continuous φ := by fun_prop
  refine ⟨φ '' C ×ˢ B, (hC.prod hB).image hφ, fun c b ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hcoverC (X₁ * c.1, X₂ * c.2)
  let y : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] :=
    (X₁⁻¹ * γ.map (algebraMap E _), X₂⁻¹ * γ.map (algebraMap E _))
  obtain ⟨δ, hδ⟩ := hcoverB (adelicUnipotentCocycle s₀ j y c + b)
  dsimp only at hγ hδ
  refine ⟨y, (δ.map (algebraMap E _), δ.map (algebraMap E _)),
    D.adelicUnipotent_mem_rationalPoints hj γ δ, _, Set.mk_mem_prod hγ hδ, ?_⟩
  -- The parameters of the product are those that were moved into `C` and `B`.
  have hX₁ : X₁⁻¹ * X₁ = 1 := by rw [← Matrix.coe_units_inv, Units.inv_mul]
  have hX₂ : X₂⁻¹ * X₂ = 1 := by rw [← Matrix.coe_units_inv, Units.inv_mul]
  rw [adelicUnipotent_mul_adelicUnipotent]
  simp only [φ]
  congr 1
  · ext : 1 <;> simp only [Matrix.mul_add, ← Matrix.mul_assoc, hX₁, hX₂, Matrix.one_mul] <;>
      exact add_comm _ _
  · ext : 1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- **The rational points are cocompact in the unipotent radical**: there is a compact set
`C ⊆ N` with `(Γ_V ∩ N) C = N`. -/
theorem exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ :
    ∃ C : Set (adelicUnipotentRadical s D.adelicK), IsCompact C ∧
      (V.rationalPoints.subgroupOf (adelicUnipotentRadical s D.adelicK) :
        Set (adelicUnipotentRadical s D.adelicK)) * C = Set.univ := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨K, hK, hcover⟩ := D.exists_isCompact_adelicUnipotent_mul_mem hj
  refine ⟨Subtype.val ⁻¹' K,
    isClosed_adelicUnipotentRadical.isClosedEmbedding_subtypeVal.isCompact_preimage hK,
    Set.eq_univ_of_forall ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨c, b, rfl⟩ := (D.mem_adelicUnipotentRadical_adelicK_iff hj).1 hg
  obtain ⟨y, z, hyz, hmem⟩ := hcover c b
  let γ : adelicUnipotentRadical s D.adelicK :=
    ⟨D.adelicUnipotent hj y z, D.adelicUnipotent_mem_adelicUnipotentRadical hj y z⟩
  exact Set.mem_mul.2 ⟨γ⁻¹, inv_mem (Subgroup.mem_subgroupOf.2 hyz), _, hmem,
    inv_mul_cancel_left γ _⟩

/-- **The rational parabolic subgroup is cocompact in the unipotent radical**: there is a compact
set `C ⊆ N` with `(P_D(E) ∩ N) C = N`. -/
theorem exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ :
    ∃ C : Set (adelicUnipotentRadical s D.adelicK), IsCompact C ∧
      (D.rationalParabolic.subgroupOf (adelicUnipotentRadical s D.adelicK) :
        Set (adelicUnipotentRadical s D.adelicK)) * C = Set.univ := by
  obtain ⟨C, hC, h_univ⟩ := D.exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ
  refine ⟨C, hC, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := Set.mem_mul.1 (h_univ.symm.subset (Set.mem_univ x))
  exact Set.mul_mem_mul (D.rationalPoints_inf_adelicUnipotentRadical_le_rationalParabolic
    ⟨hγ, γ.property⟩) hy

end TauCeti.IsotropicSplitting
