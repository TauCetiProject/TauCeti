/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Splitting

/-!
# The rational parabolic subgroup of a splitting in the adelic group

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of
signs `s` and `s₀`, and `D = (k, l, ι)` a rational isotropic splitting of `J` over `J₀` along `p`.
The **rational parabolic subgroup** `P_D(E)` (`TauCeti.IsotropicSplitting.rationalParabolic`) is
the image in the adelic unitary group `G(s)` of the parabolic subgroup of `D` over `E`, the
stabiliser of the span of `k`: the rational points `x⁻¹ γ x` with `γ k = k a`. It is a discrete
subgroup of `G(s)`, contained in the rational points `Γ_V`. These first facts need only the Gram
matrix `J₀` of the core, not its adelic frame.

Its elements are, up to rational Levi elements, the rational unipotent elements: every
`γ ∈ P_D(E)` satisfies `γ m(a, g₀) = n(x₀⁻¹ c, b)` for some `a ∈ GL_p(E)`, `g₀ ∈ Γ_{V₀}` and
matrices `c`, `b` over `E`. Together with the discreteness of `P_D(E)` and the triviality of the
intersection of the Levi elements with the unipotent elements, `m(a, g₀) = n(c, b)` only for
`(a, g₀) = 1` (`TauCeti.IsotropicSplitting.eq_one_of_adelicLevi_eq_adelicUnipotent`), these
supply the discreteness, decomposition and trivial-intersection hypotheses of
`MeasureTheory.exists_integral_cutoffMeasure_iwasawa` for the rational parabolic subgroup of `D`.
The cocompactness of the rational unipotent elements in the unipotent radical, which that unfolding
also needs, is
`TauCeti.IsotropicSplitting.exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ`.

## Main results

* `TauCeti.IsotropicSplitting.mem_rationalParabolic_iff` and
  `TauCeti.IsotropicSplitting.rationalEmbedding_mem_rationalParabolic_iff`: membership in `P_D(E)`.
* `TauCeti.IsotropicSplitting.rationalParabolic_le_rationalPoints`: `P_D(E) ⊆ Γ_V`, so `P_D(E)` is
  discrete.
* `TauCeti.IsotropicSplitting.adelicLevi_mem_rationalParabolic` and
  `TauCeti.IsotropicSplitting.adelicUnipotent_mem_rationalParabolic`: the rational Levi elements
  and the rational unipotent elements lie in `P_D(E)`.
* `TauCeti.IsotropicSplitting.rationalPoints_inf_adelicUnipotentRadical_le_rationalParabolic`: the
  rational points of the unipotent radical lie in `P_D(E)`.
* `TauCeti.IsotropicSplitting.exists_mul_adelicLevi_eq_adelicUnipotent`: every element of `P_D(E)`
  is moved to a rational unipotent element by a rational Levi element.

## Attribution

Adapted from `New.Exchange.lineStabilizer`, `New.Exchange.lineLevi_mem_lineStabilizer`,
and `New.Exchange.exists_radicalElement_eq_mul_lineLevi`
in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the splitting is along one line and the subgroup
is the rational stabiliser of that line; here `p` is any finite type and the subgroup is the image
of the parabolic subgroup.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {V : FramedHermitianSpace E s}

section Core

variable {A₀ : Matrix n₀ n₀ E} (D : IsotropicSplitting V.gram A₀ p)

/-- The **rational parabolic subgroup** `P_D(E)` of a rational splitting `D` of `V`: the image in
`G(s)` of the parabolic subgroup of `D` over `E`, that is the rational points `x⁻¹ γ x` with
`γ k = k a` for some `a ∈ GL_p(E)`. -/
noncomputable def rationalParabolic : Subgroup (adelicUnitaryGroup E s) :=
  D.parabolic.map V.rationalEmbedding

/-- The definition of `rationalParabolic`. -/
theorem rationalParabolic_def : D.rationalParabolic = D.parabolic.map V.rationalEmbedding := (rfl)

/-- An adelic unitary matrix lies in the rational parabolic subgroup exactly when it is the rational
embedding of an element of the parabolic subgroup of `D` over `E`. -/
theorem mem_rationalParabolic_iff {g : adelicUnitaryGroup E s} :
    g ∈ D.rationalParabolic ↔ ∃ γ ∈ D.parabolic, V.rationalEmbedding γ = g := by
  rw [rationalParabolic_def, Subgroup.mem_map]

/-- The rational embedding of a unitary matrix of `V` lies in the rational parabolic subgroup
exactly when the matrix lies in the parabolic subgroup of `D` over `E`. -/
@[simp]
theorem rationalEmbedding_mem_rationalParabolic_iff (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ D.rationalParabolic ↔ γ ∈ D.parabolic := by
  rw [rationalParabolic_def, Subgroup.mem_map_iff_mem V.rationalEmbedding_injective]

/-- The rational parabolic subgroup consists of rational points. -/
theorem rationalParabolic_le_rationalPoints : D.rationalParabolic ≤ V.rationalPoints := by
  rw [rationalParabolic_def, FramedHermitianSpace.rationalPoints_def]
  exact Subgroup.map_le_range _ _

/-- The rational parabolic subgroup is discrete. -/
instance discreteTopology_rationalParabolic : DiscreteTopology D.rationalParabolic :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology V.rationalPoints)
    D.rationalParabolic_le_rationalPoints

end Core

variable {s₀ : n₀ → ℤˣ} {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **Rational Levi elements lie in `P_D(E)`**: for `a ∈ GL_p(E)` and `g₀ ∈ Γ_{V₀}`, the adelic
Levi element of `(a, g₀)` lies in the rational parabolic subgroup. -/
theorem adelicLevi_mem_rationalParabolic (a : GL p E) {g₀ : adelicUnitaryGroup E s₀}
    (hg₀ : g₀ ∈ V₀.rationalPoints) :
    D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), g₀) ∈ D.rationalParabolic := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range] at hg₀
  obtain ⟨γ, rfl⟩ := hg₀
  rw [adelicLevi_eq_rationalEmbedding]
  exact Subgroup.mem_map_of_mem _ (D.levi_mem_parabolic (a, γ))

/-- **The rational points of the unipotent radical lie in `P_D(E)`**: they fix the frame
`k` of `D`. -/
theorem rationalPoints_inf_adelicUnipotentRadical_le_rationalParabolic :
    V.rationalPoints ⊓ adelicUnipotentRadical s D.adelicK ≤ D.rationalParabolic := by
  intro g hg
  obtain ⟨hg, hgN⟩ := Subgroup.mem_inf.1 hg
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range] at hg
  obtain ⟨γ, rfl⟩ := hg
  rw [rationalEmbedding_mem_rationalParabolic_iff, mem_parabolic_iff]
  refine ⟨1, ?_⟩
  -- The archimedean component `x⁻¹ γ x` fixes `x⁻¹ k`, so `γ k = k` over `E_∞`, hence over `E`.
  have h_fix := (mem_unipotentRadical_iff.1 (mem_adelicUnipotentRadical_iff.1 hgN).1).2.1
  rw [map_fst_adelicK, infiniteSplitting_k, FramedHermitianSpace.coe_rationalEmbedding] at h_fix
  have h_mul := congrArg (fun A ↦ (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) * A) h_fix
  have h_det : IsUnit (V.frame.1 : Matrix n n (InfiniteAdeleRing E)).det :=
    (isUnit_iff_isUnit_det _).1 V.frame.1.isUnit
  simp only [Units.val_mul, GeneralLinearGroup.coe_inv, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h_det] at h_mul
  refine Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective ?_
  simpa [Matrix.map_mul] using h_mul

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- **Rational unipotent elements lie in `P_D(E)`**: for matrices `c` and `b` over `E`, the adelic
unipotent element of `(x₀⁻¹ c, b)` lies in the rational parabolic subgroup. -/
theorem adelicUnipotent_mem_rationalParabolic (c : Matrix n₀ p E) (b : Matrix p p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
        (b.map (algebraMap E _), b.map (algebraMap E _)) ∈ D.rationalParabolic := by
  rw [adelicUnipotent_eq_rationalEmbedding]
  exact Subgroup.mem_map_of_mem _ (D.unipotent_mem_parabolic hj c b)

/-- **The rational parabolic subgroup modulo rational Levi elements.** Every `γ ∈ P_D(E)` satisfies
`γ m(a, g₀) = n(x₀⁻¹ c, b)` for some `a ∈ GL_p(E)`, some `g₀ ∈ Γ_{V₀}` and some matrices `c`, `b`
over `E`. -/
theorem exists_mul_adelicLevi_eq_adelicUnipotent {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ D.rationalParabolic) :
    ∃ (a : GL p E), ∃ g₀ ∈ V₀.rationalPoints, ∃ (c : Matrix n₀ p E) (b : Matrix p p E),
      γ * D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), g₀) =
        D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
          (b.map (algebraMap E _), b.map (algebraMap E _)) := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hγ
  -- The rational Levi decomposition `g = n(c, b) m(x)`, read in `G(s)`.
  obtain ⟨c, b, x, rfl⟩ := (D.mem_parabolic_iff_exists_unipotent_mul_levi hj).1 hg
  refine ⟨x.1⁻¹, V₀.rationalEmbedding x.2⁻¹, ?_, c, b, ?_⟩
  · rw [FramedHermitianSpace.rationalPoints_def]
    exact MonoidHom.mem_range.2 ⟨_, rfl⟩
  · rw [adelicLevi_eq_rationalEmbedding, adelicUnipotent_eq_rationalEmbedding, ← Prod.inv_mk]
    simp only [map_mul, map_inv, mul_inv_cancel_right]

end TauCeti.IsotropicSplitting
