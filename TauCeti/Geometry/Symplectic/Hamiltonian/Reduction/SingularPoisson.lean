/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Dynamics

import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# The Poisson bracket on a singular reduced space

Let a Lie group `G` act smoothly on a finite-dimensional boundaryless manifold `M` with a
symplectic form `σ`, and let `μ : M → 𝔤*` be a moment map of the action by fundamental vector
fields, `d⟨μ, ξ⟩ = ι_{ξ_M} σ`. For a set `S ⊆ 𝔤*` of values, such as a single value `c` or a
coadjoint orbit `O`, the level `Z = μ⁻¹(S)` need not be a submanifold when `S` contains singular
values, and when `G` acts on `Z` (for an equivariant `μ` and a coadjoint-invariant `S`) the orbit
space `Z / G` need not be a manifold. Following Arms, Cushman and Gotay, the smooth
functions on the singular reduced space `Z / G` are then *defined* algebraically: they are the
quotient

`C^∞(M)^G / I_Z`

of the smooth `G`-invariant functions by those vanishing on `Z`. This file shows that this
quotient carries the Poisson bracket of `M`:

* when `G` acts by symplectomorphisms, the Poisson bracket of two `G`-invariant functions is
  `G`-invariant (`TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`), so the invariant smooth
  functions form a Lie subalgebra of the Poisson Lie algebra of `(M, σ)`
  (`TauCeti.SmoothTwoForm.invariantPoissonLieSubalgebra`);
* the invariant smooth functions vanishing on `Z` form a Lie ideal of it
  (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`), so the quotient
  `C^∞(M)^G / I_Z` is a Lie algebra, with bracket `[f], [g] ↦ [{f, g}]`.

The ideal property is the pointwise statement
`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero`: if `f`
is a `C²` invariant function and `g` vanishes on `Z`, then `{f, g} = 0` on `Z`. Indeed
`{f, g} = -dg(X_f)`, and by Noether's theorem
(`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isMIntegralCurveOn_of_smul_invariant`) the moment
map is constant along the integral curves of the Hamiltonian vector field `X_f`, so an integral
curve through a point of `Z` stays in `Z`, where `g` vanishes; the derivative of `g` along it is
zero. No regularity of the values in `S`, freeness or properness of the action, or equivariance of
`μ` is needed, and the argument never differentiates along `Z` itself.

At a regular value `c` of a group-level moment map, with a free proper action of the coadjoint
stabilizer `G_c` on the level, the reduced space `Z / G_c` is a symplectic manifold, and the bracket
of reduced functions is the reduction of the bracket
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.poissonBracket_comp_coe_eq_comp_quotientMk`). There
the algebraic construction agrees with the geometric one: passing to reduced functions is a Lie
algebra homomorphism from the invariant Poisson Lie subalgebra to the Poisson Lie algebra of the
reduced form, whose kernel is exactly the vanishing ideal of the level
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal`). So
`C^∞(M)^G / I_Z` is identified with the Lie algebra of reduced functions of invariant functions.
Whether every smooth function on `Z / G_c` is such a reduced function is not treated here.

## Main definitions

* `TauCeti.SmoothTwoForm.invariantPoissonLieSubalgebra`: the Lie subalgebra of the Poisson Lie
  algebra formed by the `G`-invariant smooth functions.
* `TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`: its Lie ideal of functions vanishing
  on `μ⁻¹(S)`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero`: the
  Poisson bracket of an invariant function with a function vanishing on `μ⁻¹(S)` vanishes on
  `μ⁻¹(S)`.
* `TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`: for an action by symplectomorphisms, the
  Poisson bracket of invariant functions is invariant.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal`: at a
  regular value with a free proper stabilizer action, the vanishing ideal of the level is the
  kernel of the reduction homomorphism to the Poisson Lie algebra of the reduced space.

## References

* J. M. Arms, R. H. Cushman, M. J. Gotay, *A universal reduction procedure for Hamiltonian group
  actions*, in *The Geometry of Hamiltonian Systems* (T. Ratiu, ed.), MSRI Publications 22,
  Springer, 1991, 33–51.
* R. Sjamaar, E. Lerman, *Stratified symplectic spaces and reduction*, Annals of Mathematics 134
  (1991), 375–422, Section 3 (the Poisson algebra `C^∞(M)^G / I^G` of the reduced space).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### Invariance of the bracket -/

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] in
/-- **The bracket of invariant functions is invariant.** If `G` acts by symplectomorphisms of a
nondegenerate two-form `σ`, the Poisson bracket of two differentiable `G`-invariant functions is
`G`-invariant. -/
theorem poissonBracket_smul_invariant (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {f g : M → ℝ} (hf : MDifferentiable I' 𝓘(ℝ) f) (hg : MDifferentiable I' 𝓘(ℝ) g)
    (hfG : ∀ (a : G) x, f (a • x) = f x) (hgG : ∀ (a : G) x, g (a • x) = g x) (a : G) (x : M) :
    σ.poissonBracket f g (a • x) = σ.poissonBracket f g x := by
  -- The diffeomorphism `x ↦ a • x` is a symplectomorphism through which `f` and `g` factor, so
  -- the reduction of brackets along `(id, a • ·)` applies, with surjective differential.
  let φ : M ≃ₘ⟮I', I'⟯ M := Diffeomorph.smul I I' ∞ a
  have hφ : ⇑φ = fun y ↦ a • y := funext fun y ↦ Diffeomorph.smul_apply a y
  have hsurj : ∀ y, Function.Surjective (mfderiv I' I' (fun y : M ↦ a • y) y) := fun y ↦ by
    rw [← hφ]
    exact (φ.isInvertible_mfderiv (x := y) (by simp)).surjective
  have hpi : SmoothForm.mpullback (fun y : M ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ =
        SmoothForm.mpullback id contMDiff_id σ := by
    rw [hσG, SmoothForm.mpullback_id, LinearMap.id_apply]
  refine hσ.poissonBracket_eq_of_mpullback_eq contMDiff_id
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) hpi hσ (funext fun y ↦ (hfG a y).symm)
    (funext fun y ↦ (hgG a y).symm) (hf x) (hf _) (hg x) (hg _) (hsurj x) ?_
  rw [mfderiv_id]
  exact ⟨_, rfl⟩

/-! ### The Poisson ideal of a level -/

namespace IsMomentMap

variable [BoundarylessManifold I' M]

/-- **Invariant functions preserve the vanishing ideal of a level.** Let `μ` be a moment map of
the action by fundamental vector fields of a nondegenerate two-form `σ`, let `f` be a `C²`
`G`-invariant function, and let `g` vanish on the level `μ⁻¹(S)` of a set of values `S`. Then the
Poisson bracket `{f, g}` vanishes on `μ⁻¹(S)`. The level may contain singular points of `μ`. -/
theorem poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {f g : M → ℝ} (hf : ContMDiff I' 𝓘(ℝ) 2 f) (hfG : ∀ (a : G) x, f (a • x) = f x)
    {S : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hg : EqOn g 0 (μ ⁻¹' S)) {x : M}
    (hx : μ x ∈ S) : σ.poissonBracket f g x = 0 := by
  -- `{f, g} = -dg(X_f)`; where `g` is not differentiable both sides vanish by convention.
  rw [σ.poissonBracket_eq_neg_mvfderiv, neg_eq_zero]
  by_cases hgx : MDifferentiableAt I' 𝓘(ℝ) g x
  swap
  · simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hgx]
  -- A local integral curve `γ` of the `C¹` field `X_f` through `x`, on an open interval.
  have hX : ContMDiff I' I'.tangent 1 (T% (σ.hamiltonianVectorField f)) :=
    hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (hf.of_le (by norm_num))
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ) (hX x)
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.1 hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hγε
  have hmem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  -- By Noether's theorem `μ` is constant along `γ`, so `γ` stays in the level, where `g = 0`.
  have hconst : g ∘ γ =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun t ht ↦ by
      refine hg ?_
      rw [mem_preimage, h.apply_eq_of_isMIntegralCurveOn_of_smul_invariant hfG
        (hσ.isHamiltonianVectorField_hamiltonianVectorField f) isPreconnected_Ioo hγε
        (fun u _ ↦ hf.mdifferentiableAt (by simp)) hmem ht, hγ0]
      exact hx
  rw [← hγ0] at hgx ⊢
  exact hγ.mfderiv_apply_eq_zero_of_eventuallyEq_const hgx hconst

end IsMomentMap

/-! ### The Lie algebra of the singular reduced space -/

variable (I G) in
/-- The **invariant Poisson Lie subalgebra**: the `G`-invariant smooth functions, a Lie subalgebra
of the Poisson Lie algebra of `(M, σ)` when `G` acts by symplectomorphisms. -/
def invariantPoissonLieSubalgebra (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    LieSubalgebra ℝ (σ.PoissonLieAlgebra hσ) where
  carrier :=
    {f | ∀ (a : G) x, σ.poissonLieAlgebraEquiv hσ f (a • x) = σ.poissonLieAlgebraEquiv hσ f x}
  add_mem' hf hg a x := by simp [hf a x, hg a x]
  zero_mem' a x := by simp
  smul_mem' c f hf a x := by simp [hf a x]
  lie_mem' {f g} hf hg a x := by
    rw [poissonLieAlgebraEquiv_lie_apply, poissonLieAlgebraEquiv_lie_apply]
    exact poissonBracket_smul_invariant (I := I) hσ.isNondegenerate hσG
      ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.mdifferentiable (by simp))
      ((σ.poissonLieAlgebraEquiv hσ g).contMDiff.mdifferentiable (by simp)) hf hg a x

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] in
/-- Membership in the invariant Poisson Lie subalgebra is `G`-invariance. -/
@[simp]
theorem mem_invariantPoissonLieSubalgebra_iff {hσ : σ.IsSymplectic}
    {hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ} {f : σ.PoissonLieAlgebra hσ} :
    f ∈ invariantPoissonLieSubalgebra I G hσ hσG ↔
      ∀ (a : G) x, σ.poissonLieAlgebraEquiv hσ f (a • x) = σ.poissonLieAlgebraEquiv hσ f x :=
  Iff.rfl

namespace IsMomentMap

variable [BoundarylessManifold I' M]

/-- The **vanishing ideal of a level**: the `G`-invariant smooth functions vanishing on the level
`Z = μ⁻¹(S)` of a moment map, a Lie ideal of the invariant Poisson Lie subalgebra. Following Arms,
Cushman and Gotay, the quotient `C^∞(M)^G / I_Z` serves as the Lie algebra of smooth functions on
the possibly singular reduced space `Z / G`. -/
def levelVanishingLieIdeal (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (S : Set (Module.Dual ℝ (GroupLieAlgebra I G))) :
    LieIdeal ℝ (invariantPoissonLieSubalgebra I G hσ hσG) where
  carrier := {f | EqOn (σ.poissonLieAlgebraEquiv hσ f) 0 (μ ⁻¹' S)}
  add_mem' hf hg x hx := by simp [hf hx, hg hx]
  zero_mem' x _ := by simp
  smul_mem' c f hf x hx := by simp [hf hx]
  lie_mem {f g} hg x hx := by
    simp only [LieSubalgebra.coe_bracket, poissonLieAlgebraEquiv_lie_apply, Pi.zero_apply]
    exact h.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero hσ.isNondegenerate
      ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.of_le (by simp)) f.property hg hx

/-- Membership in the vanishing ideal of a level is vanishing on the level. -/
@[simp]
theorem mem_levelVanishingLieIdeal_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {hσ : σ.IsSymplectic}
    {hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ}
    {S : Set (Module.Dual ℝ (GroupLieAlgebra I G))}
    {f : invariantPoissonLieSubalgebra I G hσ hσG} :
    f ∈ h.levelVanishingLieIdeal hσ hσG S ↔
      EqOn (σ.poissonLieAlgebraEquiv hσ f) 0 (μ ⁻¹' S) :=
  Iff.rfl

end IsMomentMap

/-! ### Comparison with the reduced manifold at a regular value -/

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (hn : Module.finrank ℝ E' - Module.finrank ℝ (GroupLieAlgebra I G) = n)
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) E₀)

/-- **At a regular value the vanishing ideal is the kernel of reduction.** Let `c` be a regular
value of a group-level moment map with a free proper action of the coadjoint stabilizer `G_c` on
the level `Z = μ⁻¹(c)`, and let `η` be a symplectic form on the reduced space `Z / G_c` with
`π^* η = i^* σ`, such as the reduced symplectic form. Then passing to reduced functions,
`f ↦ f'` with `f ∘ i = f' ∘ π`, is a Lie algebra homomorphism from the invariant Poisson Lie
subalgebra to the Poisson Lie algebra of `η`, and its kernel is the vanishing ideal of the level.
So the Lie algebra `C^∞(M)^G / I_Z` of the singular construction is identified with the reduced
functions of invariant functions, with their Poisson bracket for `η`. -/
theorem exists_lieHom_ker_eq_levelVanishingLieIdeal (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ (η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E₀ (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c))) (hη : η.IsSymplectic),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
      ∃ ψ : invariantPoissonLieSubalgebra I G hσ hσG →ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη,
        ψ.ker = h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c} ∧
        ∀ (f : invariantPoissonLieSubalgebra I G hσ hσG) (z : h.levelSubMulAction c),
          η.poissonLieAlgebraEquiv hη (ψ f)
              (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
                (h.levelSubMulAction c)) z) =
            σ.poissonLieAlgebraEquiv hσ f z := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  intro η hη hpi
  let π := Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (h.levelSubMulAction c))
  -- Every invariant smooth function has a smooth reduced function.
  have hred : ∀ f : invariantPoissonLieSubalgebra I G hσ hσG, ∃ f' : η.PoissonLieAlgebra hη,
      ∀ z, η.poissonLieAlgebraEquiv hη f' (π z) = σ.poissonLieAlgebraEquiv hσ f z := fun f ↦ by
    obtain ⟨f', ⟨hf', hcomp⟩, -⟩ := h.existsUnique_contMDiff_comp_coe_eq_comp_quotientMk hreg hn d
      le_rfl (σ.poissonLieAlgebraEquiv hσ f).contMDiff fun k z ↦ f.property k z
    let F : C^∞⟮𝓘(ℝ, ProperSMul.QuotientModelSpace E₀ (Fin n → ℝ)),
      MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c); ℝ⟯ := ⟨f', hf'⟩
    refine ⟨(η.poissonLieAlgebraEquiv hη).symm F, fun z ↦ ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (congrFun hcomp z).symm
  choose red hred using hred
  -- Functions on the reduced space are determined by their pullbacks to the level.
  have huniq : ∀ {F F' : η.PoissonLieAlgebra hη}, (∀ z, η.poissonLieAlgebraEquiv hη F (π z) =
      η.poissonLieAlgebraEquiv hη F' (π z)) → F = F' := fun hFF' ↦
    PoissonLieAlgebra.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
      exact hFF' z
  let ψ : invariantPoissonLieSubalgebra I G hσ hσG →ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη :=
    { toFun := red
      map_add' f g := huniq fun z ↦ by simp [hred]
      map_smul' a f := huniq fun z ↦ by simp [hred]
      map_lie' {f g} := huniq fun z ↦ by
        -- The bracket of reduced functions is the reduced function of the bracket.
        have hb := h.poissonBracket_comp_coe_eq_comp_quotientMk hreg hn d hσ.isNondegenerate
          ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.of_le (by simp))
          ((σ.poissonLieAlgebraEquiv hσ g).contMDiff.of_le (by simp)) g.property
          (funext fun z ↦ (hred f z).symm) (funext fun z ↦ (hred g z).symm) η hη.isNondegenerate
          hpi
        rw [hred, LieSubalgebra.coe_bracket, poissonLieAlgebraEquiv_lie_apply,
          poissonLieAlgebraEquiv_lie_apply]
        exact congrFun hb z }
  have hψ : ⇑ψ = red := rfl
  refine ⟨ψ, ?_, hred⟩
  ext f
  rw [LieHom.mem_ker, IsMomentMap.mem_levelVanishingLieIdeal_iff, hψ]
  refine ⟨fun h0 x hx ↦ ?_, fun h0 ↦ huniq fun z ↦ ?_⟩
  · have := hred f ⟨x, (h.mem_levelSubMulAction (c := c)).2 hx⟩
    rw [h0, map_zero] at this
    exact this.symm
  · simp [hred, h0 ((h.mem_levelSubMulAction (c := c)).1 z.property)]

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
