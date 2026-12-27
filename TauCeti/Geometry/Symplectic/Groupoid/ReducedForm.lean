/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Isotropy.Quotient
public import TauCeti.Geometry.Symplectic.Groupoid.Level
public import TauCeti.Geometry.Symplectic.Manifold.Descent
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic

/-!
# The reduced form on the isotropy quotient of a level

Let `Γ ⇉ M` be a Lie groupoid with a nondegenerate multiplicative two-form `Ω` on its arrows,
acting smoothly on a manifold `X` along the moment map `μ : X → M`, and let `σ` be a symplectic
form on `X` which is multiplicative for the action, `act^* σ = pr_Γ^* Ω + pr_X^* σ`
(`TauCeti.SmoothTwoForm.IsMultiplicativeAction`), as for a symplectic action of a symplectic
groupoid (`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction`). Let `ξ` be a regular value of `μ`,
with level `Z = μ⁻¹(ξ)` and inclusion `i : Z → X`, on which the isotropy group `Γ_ξ` of the arrows
`ξ ⟶ ξ` acts (`TauCeti.GroupoidAction.instMulActionIsotropy`). This file proves that the
restriction `i^* σ` descends to a symplectic form on the isotropy quotient `Z / Γ_ξ`, the
symplectic reduction of the action at `ξ`.

* **The kernel of the restricted form.** At every `z ∈ Z`, the kernel of `i^* σ` is the tangent
  space of the orbit `Γ_ξ · z`, the range of the differential at the unit of `h ↦ h · z`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_bilinFormAt_mpullback_coe_fiber`). The
  differential of this orbit map is the infinitesimal action of the isotropy algebra
  (`TauCeti.IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy`), whose image in `T_z X` is
  the kernel of `σ` restricted to `T_z Z = ker dμ_z`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_inf_orthogonal_ker`); the inclusion of the
  level is injective on tangent vectors.
* **Invariance and basicness.** Every element of `Γ_ξ` preserves `i^* σ`: along the family
  `z ↦ (g, z)` of the action domain, which is constant in the arrow, multiplicativity reads
  `σ(d(g ·) v, d(g ·) w) = σ(v, w)`. When `Γ_ξ` acts freely and properly on `Z`, the orbit
  projection `q : Z → Z / Γ_ξ` is a surjective submersion whose vertical tangent space is the orbit
  tangent space (`TauCeti.IsLieGroupoidAction.ker_mfderiv_quotientMk_isotropy`), so `i^* σ` is basic
  for `q` (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.isBasic_mpullback_coe_fiber`) and its
  kernel is the kernel of `dq`.
* **The reduced form.** The reduced form `ω_red` on `Z / Γ_ξ`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`) is the descent of the closed basic
  form `i^* σ`, the unique two-form with `q^* ω_red = i^* σ`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eq_reducedForm_iff`). It is symplectic
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.isSymplectic_reducedForm`), so it is the only
  symplectic form with `q^* ω_red = i^* σ`
  (`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction`). The isotropy
  quotient has dimension `dim X - dim M - dim Γ_ξ`
  (`TauCeti.IsLieGroupoidAction.finrank_quotientModelSpace_isotropy`).

For a Hamiltonian action of a Lie group `G` read as an action of the cotangent groupoid
`T*G ⇉ 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`), the
isotropy group at `ξ` consists of the arrows `(g, ξ)` with `g` in the coadjoint stabilizer `G_ξ`,
and `Z / Γ_ξ` is the Marsden–Weinstein–Meyer reduced space `μ⁻¹(ξ) / G_ξ`. The two reduced forms
correspond under this identification
(`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap` and the module
`TauCeti.Geometry.Symplectic.Groupoid.Reduction`).

## Main results

* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_bilinFormAt_mpullback_coe_fiber`: the kernel
  of the restricted form is the orbit tangent space of the isotropy group; one inclusion,
  `range_mfderiv_smul_le_ker_bilinFormAt_mpullback_coe_fiber` in the namespace
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction`, needs no nondegeneracy.
* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.isBasic_mpullback_coe_fiber`: the restricted form
  is basic for the projection onto the isotropy quotient.
* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`: the reduced form on the isotropy
  quotient, with `TauCeti.SmoothTwoForm.IsMultiplicativeAction.mpullback_quotientMk_reducedForm`,
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction.eq_reducedForm_iff` and
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction.eval₂_reducedForm_mfderiv`.
* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.isSymplectic_reducedForm`: the reduced form is
  symplectic.
* `existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction`: the reduced symplectic form on the isotropy
  quotient exists and is unique.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 (reduction of symplectic
  groupoid actions, item (i) on p. 391).
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsMultiplicativeAction

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {Ω : SmoothTwoForm J (Quiver.Total C)} {σ : SmoothTwoForm K X} {μ : X → C}
  [GroupoidAction C μ] [IsLieGroupoidAction I J K μ] {ξ : C}

/-! ### Orbit directions of the isotropy group -/

/-- **Orbit directions are null.** For a form `σ` multiplicative for the action, the orbit
directions of the isotropy group at a point `z` of a regular level `Z = μ⁻¹(ξ)` are null for the
restriction of `σ` to `Z`: `σ(a_X(z), di w) = Ω(a, du(dμ (di w)))`, and `dμ ∘ di = 0`. -/
private theorem eval₂_mfderiv_coe_mfderiv_smul_isotropy (h : σ.IsMultiplicativeAction Ω I μ)
    (hξ : IsRegularValue K I μ ξ) (z : {x : X // μ x = ξ})
    (u : letI := IsLieGroupoid.isotropyChartedSpace I J ξ
      TangentSpace
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ) (1 : Isotropy C ξ))
    (w : letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) z) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    σ.eval₂ z.val
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val z
        (mfderiv
          𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J ξ) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) (fun h : Isotropy C ξ ↦ h • z) 1 u))
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val z w) = 0 := by
  obtain ⟨x, rfl⟩ := z
  let := IsLieGroupoid.isotropyChartedSpace I J (μ x)
  let := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  have hw : mfderiv K I μ x (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val
      (⟨x, rfl⟩ : {y : X // μ y = μ x}) w) = 0 :=
    LinearMap.mem_ker.1 (IsLieGroupoidAction.range_mfderiv_coe_fiber I J hξ
      (⟨x, rfl⟩ : {y : X // μ y = μ x}) ▸ LinearMap.mem_range_self _ w)
  rw [IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy I J x hξ u]
  refine (h.eval₂_infinitesimalAction x _ _).trans ?_
  rw [hw, map_zero, SmoothBundleForm.eval₂_zero_right]

/-- **Orbit directions are in the kernel of the restricted form.** For a form `σ` multiplicative
for the action, at every point `z` of the level `Z = μ⁻¹(ξ)` of a regular value `ξ`, the tangent
space of the orbit `Γ_ξ · z` of the isotropy group is contained in the kernel of the restriction of
`σ` to `Z`. When `σ` and `Ω` are nondegenerate and `Ω` is multiplicative it is the whole kernel
(`TauCeti.SmoothTwoForm.IsMultiplicativeAction.ker_bilinFormAt_mpullback_coe_fiber`). -/
theorem range_mfderiv_smul_le_ker_bilinFormAt_mpullback_coe_fiber
    (h : σ.IsMultiplicativeAction Ω I μ) (hξ : IsRegularValue K I μ ξ) (z : {x : X // μ x = ξ}) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    (LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        (fun h : Isotropy C ξ ↦ h • z) 1).toLinearMap :
        Submodule ℝ (TangentSpace 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) z)) ≤
      LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).bilinFormAt z) := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  rintro _ ⟨u, rfl⟩
  refine LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)
  exact (SmoothForm.bilinFormAt_apply _ _ _ _).trans ((SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
    (eval₂_mfderiv_coe_mfderiv_smul_isotropy h hξ z u w))

/-! ### The kernel of the restricted form -/

/-- **The kernel of the form restricted to a level.** For a nondegenerate multiplicative form `Ω`
on the arrows and a nondegenerate form `σ` multiplicative for the action, at every point `z` of the
level `Z = μ⁻¹(ξ)` of a regular value `ξ`, the kernel of the restriction `i^* σ` of `σ` to `Z` is
the tangent space of the orbit `Γ_ξ · z` of the isotropy group, the range of the differential at
the unit of `h ↦ h · z`. -/
theorem ker_bilinFormAt_mpullback_coe_fiber (h : σ.IsMultiplicativeAction Ω I μ)
    (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate)
    (hξ : IsRegularValue K I μ ξ) (z : {x : X // μ x = ξ}) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).bilinFormAt z) =
      LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        (fun h : Isotropy C ξ ↦ h • z) 1).toLinearMap := by
  obtain ⟨x, rfl⟩ := z
  let := IsLieGroupoid.isotropyChartedSpace I J (μ x)
  let := IsLieGroupoid.sourceFiberChartedSpace I J (μ x)
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have hrange := IsLieGroupoidAction.range_mfderiv_coe_fiber I J hξ
    (⟨x, rfl⟩ : {y : X // μ y = μ x})
  have hinj := (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).isImmersion
    |>.mfderiv_injective (by simp) (⟨x, rfl⟩ : {y : X // μ y = μ x})
  ext v
  have hv : mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val
      (⟨x, rfl⟩ : {y : X // μ y = μ x}) v ∈ (mfderiv K I μ x).ker :=
    hrange ▸ LinearMap.mem_range_self _ v
  -- Read in `T_x X` through the injective differential `di` of the inclusion, whose range is
  -- `ker dμ_x`: `v` is in the kernel exactly when `di v` is `σ`-orthogonal to `ker dμ_x`.
  have hker : v ∈ LinearMap.ker ((SmoothForm.mpullback Subtype.val
      (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).bilinFormAt
        (⟨x, rfl⟩ : {y : X // μ y = μ x})) ↔
      mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val
        (⟨x, rfl⟩ : {y : X // μ y = μ x}) v ∈
        (mfderiv K I μ x).ker ⊓ (hσ.symplecticFormAt x).orthogonal (mfderiv K I μ x).ker := by
    rw [hσ.ker_bilinFormAt_mpullback_eq_comap_orthogonal
      (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff, Submodule.mem_comap,
      hrange, Submodule.mem_inf]
    exact (and_iff_right hv).symm
  rw [hker, h.ker_inf_orthogonal_ker hΩ hnd hσ]
  -- The tangent vectors `a` of the source fibre at the unit with `dt(a) = 0` are the tangent
  -- vectors of the isotropy group, and their infinitesimal actions are the orbit directions.
  have hiso : ∀ g : {g : Quiver.Total C // g.left = μ x},
      Isotropy.toSourceFiber (1 : Isotropy C (μ x)) = g →
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun g : {g : Quiver.Total C // g.left = μ x} ↦ g.val.right) g).ker =
      LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J (μ x)) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber
          (1 : Isotropy C (μ x))).toLinearMap := by
    rintro _ rfl
    exact (IsLieGroupoid.range_mfderiv_isotropyToSourceFiber I J (μ x) 1).symm
  rw [hiso _ (Subtype.ext (Isotropy.coe_toSourceFiber 1))]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    exact ⟨u, hinj
      ((IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy I J x hξ u).trans hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, (IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy I J x hξ u).symm⟩

/-! ### Invariance and descent -/

/-- **The isotropy group preserves the restricted form.** For a form `σ` multiplicative for the
action, every element `g` of the isotropy group at a regular value `ξ` preserves the restriction
of `σ` to the level `Z = μ⁻¹(ξ)`: along the family `z ↦ (g, z)` of the action domain, constant in
the arrow, multiplicativity reads `σ(d(g ·) v, d(g ·) w) = σ(v, w)`. -/
private theorem mpullback_smul_isotropy (h : σ.IsMultiplicativeAction Ω I μ)
    (hξ : IsRegularValue K I μ ξ) (g : Isotropy C ξ) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    TauCeti.mpullback 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) (fun z : {x : X // μ x = ξ} ↦ g • z)
        (SmoothForm.mpullback Subtype.val
          (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).val =
      (SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).val := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  have := IsLieGroupoid.isManifold_isotropy I J ξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.contMDiffSMul_isotropy I J hξ
  have hval := (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff
  have hg : ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ fun z : {x : X // μ x = ξ} ↦ g • z :=
    ContMDiffSMul.contMDiff_const_smul
      (I := 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
        IsLieGroupoid.anchorRank I J ξ) → ℝ)) g
  rw [← SmoothForm.coe_mpullback _ hg, SmoothForm.mpullback_mpullback]
  congr 1
  refine SmoothBundleForm.ext_eval₂ fun z v w ↦ ?_
  -- Followed by the inclusion, `g ·` is the action of the constant arrow `g` on the level.
  have hfun : (Subtype.val ∘ fun z : {x : X // μ x = ξ} ↦ g • z) =
      fun z ↦ GroupoidAction.act g.arrow z.val (g.left_eq.trans z.property.symm) :=
    funext fun z ↦ GroupoidAction.coe_smul g z
  have key := h.eval₂_mfderiv_groupoidAct (a := fun _ : {x : X // μ x = ξ} ↦ g.arrow)
    contMDiff_const (hval.of_le (by simp)) (fun z ↦ g.left_eq.trans z.property.symm) z v w
  rw [mfderiv_const, zero_apply, SmoothBundleForm.eval₂_zero_left,
    zero_add] at key
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hfun]
  exact key

/-- **The restricted form is basic.** For a form `σ` multiplicative for the action and a regular
value `ξ` at which the isotropy group acts freely and properly on the level `Z = μ⁻¹(ξ)`, the
restriction of `σ` to `Z` is basic for the projection `q : Z → Z / Γ_ξ` onto the isotropy
quotient: it is invariant under `Γ_ξ`, whose orbits are the fibres of `q`, and the vertical
vectors of `q`, the orbit directions, are null for it. -/
theorem isBasic_mpullback_coe_fiber (h : σ.IsMultiplicativeAction Ω I μ)
    (hξ : IsRegularValue K I μ ξ) [ProperSMul (Isotropy C ξ) {x : X // μ x = ξ}]
    [IsCancelSMul (Isotropy C ξ) {x : X // μ x = ξ}] :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    RoughForm.IsBasic (V := ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      (Quotient.mk'' : {x : X // μ x = ξ} → GroupoidAction.IsotropyQuotient C μ ξ)
      (SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).val := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  have := IsLieGroupoid.isManifold_isotropy I J ξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.contMDiffSMul_isotropy I J hξ
  refine isBasic_of_mpullback_eq_of_ker_mfderiv_le (τ := fun (g : Isotropy C ξ) z ↦ g • z)
    ((IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ).contMDiff.mdifferentiable
      (by simp))
    (fun g ↦ (ContMDiffSMul.contMDiff_const_smul (n := ∞)
      (I := 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
        IsLieGroupoid.anchorRank I J ξ) → ℝ)) g).mdifferentiable (by simp))
    (fun g ↦ funext fun z ↦ Quotient.sound (MulAction.mem_orbit z g))
    (fun z z' hzz' ↦ .inr (Quotient.exact hzz'.symm)) (fun z ↦ ?_)
    (mpullback_smul_isotropy h hξ)
  -- The vertical vectors of `q` are the orbit directions, which are null.
  rw [IsLieGroupoidAction.ker_mfderiv_quotientMk_isotropy I J hξ z]
  exact h.range_mfderiv_smul_le_ker_bilinFormAt_mpullback_coe_fiber hξ z

/-! ### The reduced form -/

/-- **The reduced form of a groupoid action.** For a form `σ` multiplicative for the action and a
regular value `ξ` at which the isotropy group `Γ_ξ` acts freely and properly on the level
`Z = μ⁻¹(ξ)`, the reduced form `ω_red` on the isotropy quotient `Z / Γ_ξ` is the descent of the
basic restriction `i^* σ` along the projection `q : Z → Z / Γ_ξ`, the unique two-form with
`q^* ω_red = i^* σ` (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eq_reducedForm_iff`). It is
symplectic when `σ` is symplectic and `Ω` is nondegenerate and multiplicative
(`TauCeti.SmoothTwoForm.IsMultiplicativeAction.isSymplectic_reducedForm`). -/
def reducedForm (h : σ.IsMultiplicativeAction Ω I μ) (hξ : IsRegularValue K I μ ξ)
    [ProperSMul (Isotropy C ξ) {x : X // μ x = ξ}]
    [IsCancelSMul (Isotropy C ξ) {x : X // μ x = ξ}] :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    SmoothTwoForm
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      (GroupoidAction.IsotropyQuotient C μ ξ) :=
  letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
  letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
  haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  SmoothForm.descendedForm (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ)
    Quotient.mk''_surjective _ (h.isBasic_mpullback_coe_fiber hξ)

variable [ProperSMul (Isotropy C ξ) {x : X // μ x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // μ x = ξ}]

/-- The reduced form pulls back along the projection `q : Z → Z / Γ_ξ` onto the isotropy quotient
to the restriction of `σ` to the level `Z = μ⁻¹(ξ)`: `q^* ω_red = i^* σ`. -/
@[simp]
theorem mpullback_quotientMk_reducedForm (h : σ.IsMultiplicativeAction Ω I μ)
    (hξ : IsRegularValue K I μ ξ) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    SmoothForm.mpullback Quotient.mk''
        (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ).contMDiff
        (h.reducedForm hξ) =
      SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  exact SmoothForm.mpullback_descendedForm

/-- **Uniqueness of the reduced form**: it is the only two-form on the isotropy quotient
`Z / Γ_ξ` whose pullback along the projection `q : Z → Z / Γ_ξ` is the restriction of `σ` to the
level `Z = μ⁻¹(ξ)`. -/
theorem eq_reducedForm_iff (h : σ.IsMultiplicativeAction Ω I μ) (hξ : IsRegularValue K I μ ξ)
    {η : letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
      letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
      haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
      haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
      SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J ξ) → ℝ)
          (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
        (GroupoidAction.IsotropyQuotient C μ ξ)} :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    η = h.reducedForm hξ ↔
      SmoothForm.mpullback Quotient.mk''
          (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  exact SmoothForm.eq_descendedForm_iff

/-- The reduced form evaluates on images under the differential of the projection
`q : Z → Z / Γ_ξ` as the restriction of `σ` to the level `Z = μ⁻¹(ξ)`:
`ω_red(dq v, dq w) = σ(di v, di w)`. -/
theorem eval₂_reducedForm_mfderiv (h : σ.IsMultiplicativeAction Ω I μ)
    (hξ : IsRegularValue K I μ ξ) (z : {x : X // μ x = ξ})
    (v w : letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) z) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    SmoothBundleForm.eval₂ (h.reducedForm hξ)
        (Quotient.mk'' z : GroupoidAction.IsotropyQuotient C μ ξ)
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
          𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
              IsLieGroupoid.anchorRank I J ξ) → ℝ)
            (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
          Quotient.mk'' z v)
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
          𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
              IsLieGroupoid.anchorRank I J ξ) → ℝ)
            (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
          Quotient.mk'' z w) =
      SmoothBundleForm.eval₂ σ z.val
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val z v)
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val z w) := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  exact (SmoothTwoForm.eval₂_descendedForm_mfderiv z v w).trans (SmoothForm.eval₂_mpullback ..)

/-- **The reduced form is symplectic.** For a nondegenerate multiplicative form `Ω` on the arrows
and a symplectic form `σ` multiplicative for the action, the reduced form on the isotropy quotient
`Z / Γ_ξ` is symplectic: the restriction of `σ` to the level is closed, and its kernel, the
orbit tangent space of the isotropy group, is the kernel of the differential of the projection. -/
theorem isSymplectic_reducedForm (h : σ.IsMultiplicativeAction Ω I μ)
    (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate) (hσ : σ.IsSymplectic)
    (hξ : IsRegularValue K I μ ξ) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    (h.reducedForm hξ).IsSymplectic := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  exact isSymplectic_descendedForm_iff.2 ⟨hσ.isClosed.mpullback _ _, fun z ↦
    (h.ker_bilinFormAt_mpullback_coe_fiber hΩ hnd hσ.isNondegenerate hξ z).trans
      (IsLieGroupoidAction.ker_mfderiv_quotientMk_isotropy I J hξ z).symm⟩

/-- **The reduced symplectic form of a symplectic groupoid action.** Let `Ω` be a nondegenerate
multiplicative form on the arrows of a Lie groupoid acting on `X` along `μ`, let `σ` be a
symplectic form on `X` multiplicative for the action, and let `ξ` be a regular value of `μ` at
which the isotropy group `Γ_ξ` acts freely and properly on the level `Z = μ⁻¹(ξ)`. Then there is a
unique symplectic form `ω_red` on the isotropy quotient `Z / Γ_ξ` whose pullback along the
projection `q : Z → Z / Γ_ξ` is the restriction of `σ` to `Z`, `q^* ω_red = i^* σ`: the reduced
form `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback
    (h : σ.IsMultiplicativeAction Ω I μ) (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate)
    (hσ : σ.IsSymplectic) (hξ : IsRegularValue K I μ ξ) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    ∃! η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J ξ) → ℝ)
          (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
        (GroupoidAction.IsotropyQuotient C μ ξ),
      η.IsSymplectic ∧
        SmoothForm.mpullback Quotient.mk''
            (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ :=
  ⟨h.reducedForm hξ, ⟨h.isSymplectic_reducedForm hΩ hnd hσ hξ,
    h.mpullback_quotientMk_reducedForm hξ⟩, fun _ hη ↦ (h.eq_reducedForm_iff hξ).2 hη.2⟩

end IsMultiplicativeAction

end SmoothTwoForm

end TauCeti
