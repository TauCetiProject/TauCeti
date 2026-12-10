/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra.Invariant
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

* when `G` acts by symplectomorphisms, the invariant smooth functions form a Lie subalgebra of the
  Poisson Lie algebra of `(M, σ)` (`TauCeti.SmoothTwoForm.invariantPoissonLieSubalgebra`, from
  `TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra.Invariant`);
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
When moreover `G` is compact and `M` is σ-compact, every smooth function `f'` on the reduced
space `Z / G_c` is such a reduced function, whether or not `c` is fixed by the coadjoint action:
the function `(x, g G_c) ↦ f' [g⁻¹ • x]` on the preimage `μ⁻¹(O)` of the coadjoint orbit `O` of
`c` has a smooth extension to `M`, and averaging that extension over `G` gives an invariant smooth
function on `M` with the same restriction to `Z`
(`exists_contMDiff_smul_invariant_comp_coe_eq_comp_quotientMk`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So reduction is onto
(`exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective`, in the same namespace), and
`C^∞(M)^G / I_Z` is isomorphic as a Lie algebra to the Poisson Lie algebra of the reduced space
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.nonempty_lieEquiv_quotient_levelVanishingLieIdeal`).
For a proper action of a group that need not be compact, both statements hold at values `c` fixed
by the coadjoint action, where the level is itself a closed invariant submanifold
(`exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_forall` and
`nonempty_lieEquiv_quotient_levelVanishingLieIdeal_of_forall`, in the same namespace).

## Main definitions

* `TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`: the Lie ideal of the invariant
  Poisson Lie subalgebra formed by the functions vanishing on `μ⁻¹(S)`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero`: the
  Poisson bracket of an invariant function with a function vanishing on `μ⁻¹(S)` vanishes on
  `μ⁻¹(S)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal`: at a
  regular value with a free proper stabilizer action, the vanishing ideal of the level is the
  kernel of the reduction homomorphism to the Poisson Lie algebra of the reduced space.
* `exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: for a compact group `G` and a σ-compact `M`, at
  any regular value with a free `G_c`-action on the level, this homomorphism is moreover
  surjective.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.nonempty_lieEquiv_quotient_levelVanishingLieIdeal`:
  for a compact group `G` and a σ-compact `M`, at any regular value with a free `G_c`-action on the
  level, `C^∞(M)^G / I_Z` is isomorphic to the Poisson Lie algebra of the reduced space `Z / G_c`.
* `exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_forall` and
  `nonempty_lieEquiv_quotient_levelVanishingLieIdeal_of_forall`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the same for a proper action of a possibly
  noncompact group `G`, at regular values fixed by the coadjoint action.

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
  -- By Noether's theorem `μ` is constant along the integral curves of the `C¹` field `X_f`, so
  -- those through `x` stay in the level, where `g = 0`.
  have hX : ContMDiff I' I'.tangent 1 (T% (σ.hamiltonianVectorField f)) :=
    hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (hf.of_le (by norm_num))
  refine mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn (hX x) hgx
    fun γ a b hγ t₀ ht₀ hγt₀ t ht ↦ ?_
  refine (hg ?_).trans (hg hx).symm
  rw [mem_preimage, h.apply_eq_of_isMIntegralCurveOn_of_smul_invariant hfG
    (hσ.isHamiltonianVectorField_hamiltonianVectorField f) isPreconnected_Ioo hγ
    (fun u _ ↦ hf.mdifferentiableAt (by simp)) ht₀ ht, hγt₀]
  exact hx

end IsMomentMap

/-! ### The Lie algebra of the singular reduced space -/

namespace IsMomentMap

variable [BoundarylessManifold I' M]

/-- The **vanishing ideal of a level**: the `G`-invariant smooth functions vanishing on the level
`Z = μ⁻¹(S)` of a moment map, a Lie ideal of the invariant Poisson Lie subalgebra. When `G`
preserves `Z`, for instance for an equivariant `μ` and a coadjoint-invariant `S`, the quotient
`C^∞(M)^G / I_Z` serves, following Arms, Cushman and Gotay, as the Lie algebra of smooth functions
on the possibly singular reduced space `Z / G`. -/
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
      ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.of_le (by simp))
      (mem_invariantPoissonLieSubalgebra_iff.1 f.property) hg hx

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
      le_rfl (σ.poissonLieAlgebraEquiv hσ f).contMDiff
      fun k z ↦ mem_invariantPoissonLieSubalgebra_iff.1 f.property k z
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
          ((σ.poissonLieAlgebraEquiv hσ g).contMDiff.of_le (by simp))
          (mem_invariantPoissonLieSubalgebra_iff.1 g.property)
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

/-- **Reduction is onto once reduced functions lift.** If every smooth function on the reduced space
`Z / G_c` is the reduced function of a `G`-invariant smooth function on `M`, then the reduction
homomorphism of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal` is
onto, with the same kernel. -/
private theorem exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_lift
    (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (hlift : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      ∀ F : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c) → ℝ,
        ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace E₀ (Fin n → ℝ)) 𝓘(ℝ) ∞ F →
        ∃ f : M → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f ∧ (∀ (g : G) (x : M), f (g • x) = f x) ∧
          f ∘ Subtype.val = F ∘ Quotient.mk
            (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.levelSubMulAction c))) :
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
        ψ.ker = h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c} ∧ Function.Surjective ψ ∧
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
  obtain ⟨ψ, hker, hψ⟩ := h.exists_lieHom_ker_eq_levelVanishingLieIdeal hreg hn d hσ hσG η hη hpi
  refine ⟨ψ, hker, fun F ↦ ?_, hψ⟩
  -- Lift the reduced function `F` to a `G`-invariant smooth function on `M`.
  obtain ⟨f, hf, hfG, hfF⟩ := hlift _ (η.poissonLieAlgebraEquiv hη F).contMDiff
  let f₁ : C^∞⟮I', M; ℝ⟯ := ⟨f, hf⟩
  let f₀ : invariantPoissonLieSubalgebra I G hσ hσG :=
    ⟨(σ.poissonLieAlgebraEquiv hσ).symm f₁,
      mem_invariantPoissonLieSubalgebra_iff.2 fun a x ↦ by
        rw [LinearEquiv.apply_symm_apply]
        exact hfG a x⟩
  refine ⟨f₀, PoissonLieAlgebra.ext fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  rw [hψ f₀ z, LinearEquiv.apply_symm_apply]
  exact congrFun hfF z

/-- A surjective Lie algebra homomorphism with kernel `J` identifies the quotient by `J` with its
target. -/
private theorem nonempty_lieEquiv_quotient_of_ker_eq {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] {J : LieIdeal ℝ L} (ψ : L →ₗ⁅ℝ⁆ L') (hker : ψ.ker = J)
    (hsurj : Function.Surjective ψ) : Nonempty ((L ⧸ J) ≃ₗ⁅ℝ⁆ L') := by
  subst hker
  exact ⟨ψ.quotKerEquivRange.trans
    ((LieEquiv.ofEq _ _ (congrArg SetLike.coe (ψ.range_eq_top.2 hsurj))).trans
      LieSubalgebra.topEquiv)⟩

/-- **For a compact group the reduction of invariant functions is onto.** Let moreover `G` be
compact and `M` σ-compact. Then the reduction homomorphism of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal` is also
surjective: every smooth function on the reduced space `Z / G_c` is the reduced function of a
`G`-invariant smooth function on `M`. The value `c` need not be fixed by the coadjoint action. -/
theorem exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective [I.Boundaryless]
    [CompactSpace G] [T2Space G] [SigmaCompactSpace M] (hσ : σ.IsSymplectic)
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
        ψ.ker = h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c} ∧ Function.Surjective ψ ∧
        ∀ (f : invariantPoissonLieSubalgebra I G hσ hσG) (z : h.levelSubMulAction c),
          η.poissonLieAlgebraEquiv hη (ψ f)
              (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
                (h.levelSubMulAction c)) z) =
            σ.poissonLieAlgebraEquiv hσ f z := by
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  exact h.exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_lift hreg hn d hσ hσG
    fun _ hF ↦ h.exists_contMDiff_smul_invariant_comp_coe_eq_comp_quotientMk hreg hn d (k := ⊤) hF

/-- **The algebraic and the geometric reduced Lie algebras agree.** For a compact group `G`, a
σ-compact manifold `M` and a regular value `c` with a free action of the coadjoint stabilizer
`G_c` on the level `Z = μ⁻¹(c)`, the Lie algebra `C^∞(M)^G / I_Z` of Arms, Cushman and Gotay is
isomorphic to the Poisson Lie algebra of the reduced space `Z / G_c`, for any symplectic form `η`
on it with `π^* η = i^* σ`, such as the reduced symplectic form. -/
theorem nonempty_lieEquiv_quotient_levelVanishingLieIdeal [I.Boundaryless] [CompactSpace G]
    [T2Space G] [SigmaCompactSpace M] (hσ : σ.IsSymplectic)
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
      Nonempty ((invariantPoissonLieSubalgebra I G hσ hσG ⧸
          h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c}) ≃ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  intro η hη hpi
  obtain ⟨ψ, hker, hsurj, -⟩ :=
    h.exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective hreg hn d hσ hσG η hη hpi
  exact nonempty_lieEquiv_quotient_of_ker_eq ψ hker hsurj

/-- **For a proper action the reduction of invariant functions is onto at coadjoint-fixed
values.** Let `M` be σ-compact and let `c` be fixed by the coadjoint action of `G`, as is every
value for a commutative group. The group `G` need not be compact. Then the reduction homomorphism
of `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_lieHom_ker_eq_levelVanishingLieIdeal` is
also surjective: every smooth function on the reduced space `Z / G` is the reduced function of a
`G`-invariant smooth function on `M`. -/
theorem exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_forall [T2Space G]
    [SigmaCompactSpace M] (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    (hσ : σ.IsSymplectic)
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
        ψ.ker = h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c} ∧ Function.Surjective ψ ∧
        ∀ (f : invariantPoissonLieSubalgebra I G hσ hσG) (z : h.levelSubMulAction c),
          η.poissonLieAlgebraEquiv hη (ψ f)
              (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
                (h.levelSubMulAction c)) z) =
            σ.poissonLieAlgebraEquiv hσ f z := by
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  exact h.exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_lift hreg hn d hσ hσG
    fun _ hF ↦
      h.exists_contMDiff_smul_invariant_comp_coe_eq_comp_quotientMk_of_forall hreg hn d hc
        (k := ⊤) hF

/-- **The algebraic and the geometric reduced Lie algebras agree for proper actions at
coadjoint-fixed values.** For a proper action of a possibly noncompact group `G` on a σ-compact
manifold `M`, and a regular value `c` fixed by the coadjoint action with a free action of `G` on
the level `Z = μ⁻¹(c)`, the Lie algebra `C^∞(M)^G / I_Z` of Arms, Cushman and Gotay is isomorphic
to the Poisson Lie algebra of the reduced space `Z / G`, for any symplectic form `η` on it with
`π^* η = i^* σ`, such as the reduced symplectic form. -/
theorem nonempty_lieEquiv_quotient_levelVanishingLieIdeal_of_forall [T2Space G]
    [SigmaCompactSpace M] (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    (hσ : σ.IsSymplectic)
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
      Nonempty ((invariantPoissonLieSubalgebra I G hσ hσG ⧸
          h.toIsMomentMap.levelVanishingLieIdeal hσ hσG {c}) ≃ₗ⁅ℝ⁆ η.PoissonLieAlgebra hη) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  intro η hη hpi
  obtain ⟨ψ, hker, hsurj, -⟩ :=
    h.exists_lieHom_ker_eq_levelVanishingLieIdeal_and_surjective_of_forall hreg hn d hc hσ hσG η
      hη hpi
  exact nonempty_lieEquiv_quotient_of_ker_eq ψ hker hsurj

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
