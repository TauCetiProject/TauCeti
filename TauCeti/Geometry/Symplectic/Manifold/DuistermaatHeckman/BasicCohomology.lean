/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicForm
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.GaussManin

/-!
# The Gauss–Manin transport and the variation of reduced classes for locally free reduction

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*` for the fundamental
vector fields, `ι_{ξ_M} σ = d μ_ξ`, and let the segment `[c₀, c₁]` of `𝔤*` consist of regular
values. Where `σ` is nondegenerate the action on the levels over the segment is locally free but
in general not free, so the reduced spaces are orbifolds. Their de Rham cohomology is the basic
cohomology of the levels, `TauCeti.basicCohomology`: closed basic forms modulo exterior derivatives
of basic forms. This file states the Duistermaat–Heckman theorem in it. Let the levels `μ⁻¹(c₀)`
and `μ⁻¹(c₁)` be presented by `G`-equivariant smooth embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`.

* **Reduced classes.** For a smooth equivariant map `f : P → M` into one level of `μ`, the form
  `f^* σ` is closed and basic, and represents a class `[f^* σ] ∈ H²_bas(P)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.basicClass`). For the inclusion of a level this is the class
  of the reduced form.
* **Gauss–Manin transport.** A *level transport* is a `G`-equivariant diffeomorphism
  `e : P₀ ≃ P₁` with a smooth equivariant homotopy `Φ : P₀ × [0, 1] → M` from `i₀` to `i₁ ∘ e`
  along which `μ` moves linearly from `c₀` to `c₁`. Level transports exist, and all of them induce
  the same isomorphism `T : H^k_bas(P₁) ≃ H^k_bas(P₀)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.basicCohomology_equivOfDiffeomorph_eq`). This isomorphism is
  `TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`.
* **Variation.** For every invariant one-form `α` on `P₀` with `α(ξ_{P₀}) = -(c₁ - c₀)(ξ)`,

  `T [i₁^* σ] = [i₀^* σ] + [dα]`

  (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_basicClass`). When `c₁ - c₀` is fixed by
  the coadjoint action, as for every value of a torus, one may take `α = ⟨c₁ - c₀, A⟩` for a
  connection form `A` of the level, `A(ξ_{P₀}) = -ξ`, so that `[dα] = ⟨c₁ - c₀, [dA]⟩`
  (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_basicClass_of_connection`). For a torus
  `dA` is the curvature of `A`, and this is the variation `[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F]⟩`
  of Duistermaat and Heckman for the orbifold reduced spaces.

No freeness of the action on the levels is assumed, and nondegeneracy of `σ` is not used. When
the action on the levels is free, the corresponding statements in the de Rham cohomology of the
quotient manifolds are
`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq` and
`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
-/

public section

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The pairing of a connection form with an invariant covector -/

section Connection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [T2Space P]
  [MulAction G P] [ContMDiffSMul I I' ∞ G P]

/-- **The pairing of the derivative of a connection form with an invariant covector is basic.**
Let `A` be a `𝔤`-valued one-form on `P` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_P) = -ξ`, and let
`ν` be fixed by the coadjoint action. Then `⟨ν, dA⟩` is a basic two-form. -/
theorem mapCoeff_mextDerivₗ_mem_basicForms_of_connection {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I' P E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (mextDerivₗ I' 1 A) ∈
      basicForms I G I' P ℝ 2 := by
  -- The pairing `⟨ν, A⟩` is invariant, takes the value `-ν(ξ)` on `ξ_P`, and `d⟨ν, A⟩ = ⟨ν, dA⟩`.
  rw [← SmoothForm.mextDerivₗ_mapCoeff]
  exact mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq (c := -ν)
    (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hν g))
    fun p ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA p ξ) ν

end Connection

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Reduced classes in basic cohomology -/

section BasicClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]

/-- **The reduced form of a level is basic.** Let `σ` be a `G`-invariant two-form with moment map
`μ` for the fundamental vector fields, and let `f : P → M` be a smooth `G`-equivariant map into one
level of `μ`. Then `f^* σ` is a basic form on `P`. -/
theorem mpullback_mem_basicForms (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f : P → M} (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) p, f (g • p) = g • f p)
    (hfμ : ∀ p, μ (f p) = c) : SmoothForm.mpullback f hf σ ∈ basicForms I G I' P ℝ 2 := by
  refine mem_basicForms.2 ⟨fun g ↦ ?_, h.mpullback_apply_eq_zero_of_mem_orbitTangent hf hfG hfμ⟩
  rw [SmoothForm.mpullback_mpullback]
  refine (SmoothForm.mpullback_congr _
    ((ContMDiffSMul.contMDiff_const_smul (I := I) g).comp hf) (funext (hfG g)) σ).trans ?_
  rw [← SmoothForm.mpullback_mpullback f _ hf (ContMDiffSMul.contMDiff_const_smul (I := I) g),
    hσinv]

/-- **The reduced class of a level in basic cohomology.** For a closed `G`-invariant two-form `σ`
with moment map `μ` and a smooth `G`-equivariant map `f : P → M` into one level of `μ`, such as the
inclusion of a level, the class of `f^* σ` in the basic cohomology of `P`. -/
def basicClass (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f : P → M} (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) p, f (g • p) = g • f p)
    (hfμ : ∀ p, μ (f p) = c) : basicCohomology I G I' P 2 :=
  basicCohomology.mk I G (SmoothForm.mpullback f hf σ) (h.mpullback_mem_basicForms hσinv hf hfG hfμ)
    (by rw [SmoothForm.mextDerivₗ_mpullback, (mem_closedForms_iff_mextDerivₗ_eq_zero J _).1
      hσ.mem_closedForms, map_zero])

/-- The reduced class is the class of the pulled back form. -/
theorem basicClass_def (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f : P → M} (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) p, f (g • p) = g • f p)
    (hfμ : ∀ p, μ (f p) = c) (hd : mextDerivₗ I' 2 (SmoothForm.mpullback f hf σ) = 0) :
    h.basicClass hσ hσinv hf hfG hfμ = basicCohomology.mk I G (SmoothForm.mpullback f hf σ)
      (h.mpullback_mem_basicForms hσinv hf hfG hfμ) hd :=
  (rfl)

/-- Equivariant smooth maps pull reduced classes back to reduced classes: if `f : P → M` maps
into a level of `μ` and `e : Q → P` is smooth and equivariant, then
`e^* [f^* σ] = [(f ∘ e)^* σ]`. -/
theorem map_basicClass (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f : P → M} (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) p, f (g • p) = g • f p)
    (hfμ : ∀ p, μ (f p) = c)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q] [IsManifold I'' ∞ Q] [MulAction G Q]
    [ContMDiffSMul I I'' ∞ G Q] {e : Q → P} (he : ContMDiff I'' I' ∞ e)
    (heG : ∀ (g : G) q, e (g • q) = g • e q) :
    basicCohomology.map contMDiff_id e he heG 2 (h.basicClass hσ hσinv hf hfG hfμ) =
      h.basicClass hσ hσinv (f := fun q ↦ f (e q)) (hf.comp he)
        (fun g q ↦ by rw [heG, hfG]) (fun q ↦ hfμ (e q)) := by
  rw [basicClass, basicCohomology.map_mk, basicClass]
  congr 1
  exact SmoothForm.mpullback_mpullback e f he hf σ

/-- **The variation of the reduced class along a level homotopy.** Let `Φ : P × [0, 1] → M` be a
smooth `G`-equivariant homotopy along which `μ` moves linearly from `c₀` to `c₁`, from `f₀` to `f₁`,
and let `α` be an invariant one-form on `P` with `α(ξ_P) = -(c₁ - c₀)(ξ)`. Then
`[f₁^* σ] = [f₀^* σ] + [dα]` in the basic cohomology of `P`. -/
theorem basicClass_eq_basicClass_add_transgression [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space P]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f₀ f₁ : P → M} (hf₀ : ContMDiff I' J ∞ f₀) (hf₀G : ∀ (g : G) p, f₀ (g • p) = g • f₀ p)
    (hf₀μ : ∀ p, μ (f₀ p) = c₀) (hf₁ : ContMDiff I' J ∞ f₁)
    (hf₁G : ∀ (g : G) p, f₁ (g • p) = g • f₁ p) (hf₁μ : ∀ p, μ (f₁ p) = c₁)
    {Φ : P × Icc (0 : ℝ) 1 → M} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = f₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = f₁ p) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = (-(c₁ - c₀)) ξ) :
    h.basicClass hσ hσinv hf₁ hf₁G hf₁μ =
      h.basicClass hσ hσinv hf₀ hf₀G hf₀μ + basicCohomology.transgression α hαinv hα := by
  obtain ⟨β, hβinv, hβ, hΦβ⟩ :=
    h.exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ hσ hσinv hΦ hΦμ hΦG hαinv hα
  obtain rfl : (fun p ↦ Φ (p, 0)) = f₀ := funext hΦ₀
  obtain rfl : (fun p ↦ Φ (p, 1)) = f₁ := funext hΦ₁
  rw [basicClass, basicClass, basicCohomology.transgression_def hαinv hα
      (mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq hαinv hα)
      (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) α),
    ← basicCohomology.mk_add, basicCohomology.mk_eq_mk_iff]
  exact ⟨β, mem_basicForms_succ.2 ⟨hβinv, fun p ξ v ↦ by rw [Subsingleton.elim v ![], hβ]⟩, hΦβ⟩

end BasicClass

/-! ### The Gauss–Manin transport -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁]

/-- **The transport of basic cohomology between levels is well defined.** Let a compact Lie group
`G` act smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`,
and let `dμ_x` be surjective wherever `μ x` lies on the segment from `c₀` to `c₁`. Let
`i₁ : P₁ → M` be a `G`-equivariant smooth embedding whose image contains the level `μ⁻¹(c₁)`. The
actions on `P₀` and `P₁` need not be free or proper.

Let `e, e' : P₀ ≃ P₁` be `G`-equivariant diffeomorphisms, and let `Φ, Φ' : P₀ × [0, 1] → M` be
smooth `G`-equivariant homotopies along which `μ` moves linearly from `c₀` to `c₁`, starting at the
same map and ending at `i₁ ∘ e` and `i₁ ∘ e'`. Then `e` and `e'` induce the same isomorphism on
basic cohomology in every degree. -/
theorem basicCohomology_equivOfDiffeomorph_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₁ : P₁ → M} (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁)
    (e e' : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (he' : ∀ (g : G) p, e' (g • p) = g • e' p) {Φ Φ' : P₀ × Icc (0 : ℝ) 1 → M}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ) (hΦ' : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ')
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦ'μ : ∀ p t, μ (Φ' (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hΦ'G : ∀ (g : G) p t, Φ' (g • p, t) = g • Φ' (p, t)) (hΦ₀ : ∀ p, Φ' (p, 0) = Φ (p, 0))
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p)) (hΦ'₁ : ∀ p, Φ' (p, 1) = i₁ (e' p)) (k : ℕ) :
    basicCohomology.equivOfDiffeomorph (I := I) e he k =
      basicCohomology.equivOfDiffeomorph (I := I) e' he' k := by
  obtain ⟨L, L', ⟨hL, hL'⟩, ⟨hLG, hL'G⟩, hL'L, hL₁, hL'₁⟩ :=
    h.exists_equivariant_homotopies_of_level_homotopies hμG b hμp hreg hi₁ hi₁G hi₁μ hΦ hΦ' hΦμ
      hΦ'μ hΦG hΦ'G hΦ₀ hΦ₁ hΦ'₁
  -- Both maps are equivariantly homotopic to the common starting map `L (·, 0)`.
  have hf₀ : ContMDiff I' I' ∞ fun p ↦ L (p, 0) := hL.comp (contMDiff_id.prodMk contMDiff_const)
  refine LinearEquiv.ext fun c ↦ ?_
  rw [basicCohomology.equivOfDiffeomorph_apply, basicCohomology.equivOfDiffeomorph_apply,
    ← basicCohomology.map_eq_of_homotopy contMDiff_id hf₀ e.contMDiff (fun g p ↦ hLG g p 0) he hL
      hLG (fun _ ↦ rfl) hL₁,
    ← basicCohomology.map_eq_of_homotopy contMDiff_id hf₀ e'.contMDiff (fun g p ↦ hLG g p 0) he' hL'
      hL'G hL'L hL'₁]

section GaussManin

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
  (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
  (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
  {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
  (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
  (hi₁μ : range i₁ = μ ⁻¹' {c₁})

/-- **The Gauss–Manin transport for locally free reduction.** Let a compact Lie group `G` act
smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`, let
`dμ_x` be surjective wherever `μ x` lies on the segment from `c₀` to `c₁`, and let the levels
`μ⁻¹(c₀)` and `μ⁻¹(c₁)` be the images of equivariant smooth embeddings `i₀ : P₀ → M` and
`i₁ : P₁ → M`. This is the isomorphism `H^k_bas(P₁) ≃ H^k_bas(P₀)` of basic cohomology induced by
moving `μ⁻¹(c₀)` equivariantly through the levels over the segment. It does not depend on how the
levels are moved (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_eq`). -/
def gaussManinTransport (k : ℕ) : basicCohomology I G I' P₁ k ≃ₗ[ℝ] basicCohomology I G I' P₀ k :=
  let H := h.exists_equivariant_diffeomorph_and_homotopy hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  basicCohomology.equivOfDiffeomorph H.choose H.choose_spec.choose_spec.1 k

/-- **Every level transport computes the Gauss–Manin transport.** If `e : P₀ ≃ P₁` is an equivariant
diffeomorphism and `Φ : P₀ × [0, 1] → M` a smooth equivariant homotopy from `i₀` to `i₁ ∘ e` along
which `μ` moves linearly from `c₀` to `c₁`, then the Gauss–Manin transport is pullback along `e`. -/
theorem gaussManinTransport_eq (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    {Φ : P₀ × Icc (0 : ℝ) 1 → M} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = i₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p)) (k : ℕ) :
    h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      basicCohomology.equivOfDiffeomorph e he k := by
  let H := h.exists_equivariant_diffeomorph_and_homotopy hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  obtain ⟨he', hΦ', hΦ'μ, hΦ'G, hΦ'₀, hΦ'₁⟩ := H.choose_spec.choose_spec
  exact h.basicCohomology_equivOfDiffeomorph_eq hμG b hμp hreg hi₁ hi₁G hi₁μ.ge _ e he' he hΦ' hΦ
    hΦ'μ hΦμ hΦ'G hΦG (fun p ↦ (hΦ₀ p).trans (hΦ'₀ p).symm) hΦ'₁ hΦ₁ k

variable [FiniteDimensional ℝ E'] [I'.Boundaryless]

/-- **The Duistermaat–Heckman variation for locally free reduction.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`, let `σ` be closed and `G`-invariant. For
every invariant one-form `α` on `P₀` with `α(ξ_{P₀}) = -(c₁ - c₀)(ξ)`, the Gauss–Manin transport `T`
satisfies `T [i₁^* σ] = [i₀^* σ] + [dα]` in the basic cohomology of `P₀`, the de Rham cohomology
of the reduced space at `c₀` as an orbifold. -/
theorem gaussManinTransport_basicClass (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    [T2Space P₀] {α : SmoothForm I' P₀ ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = (-(c₁ - c₀)) ξ) :
    h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) +
        basicCohomology.transgression α hαinv hα := by
  obtain ⟨e, Φ, he, hΦ, hΦμ, hΦG, hΦ₀, hΦ₁⟩ :=
    h.exists_equivariant_diffeomorph_and_homotopy hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  rw [h.gaussManinTransport_eq hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ e he hΦ hΦμ hΦG hΦ₀ hΦ₁,
    basicCohomology.equivOfDiffeomorph_apply, h.map_basicClass]
  exact h.basicClass_eq_basicClass_add_transgression hσ hσinv _ _ _ _ _ _ hΦ hΦμ hΦG hΦ₀ hΦ₁
    hαinv hα

/-- **The Duistermaat–Heckman variation with a connection form.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_basicClass`, suppose that `c₁ - c₀` is fixed
by the coadjoint action, as for every value of a torus, and let `A` be a `𝔤`-valued one-form on `P₀`
with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{P₀}) = -ξ`. Then the Gauss–Manin transport carries the
reduced class at `c₁` to the reduced class at `c₀` plus the class of the closed basic form
`⟨c₁ - c₀, dA⟩` (`TauCeti.mapCoeff_mextDerivₗ_mem_basicForms_of_connection`); for a torus, `dA` is
the curvature of `A`. -/
theorem gaussManinTransport_basicClass_of_connection (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    [T2Space P₀] (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀)
    {A : SmoothForm I' P₀ E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ) :
    h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) +
        basicCohomology.mk I G _ (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hc hAinv hA)
          (by
            rw [SmoothForm.mextDerivₗ_mapCoeff]
            exact (congrArg _ (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) A)).trans
              (map_zero _)) := by
  -- The pairing `α = ⟨c₁ - c₀, A⟩` is invariant, and `dα = ⟨c₁ - c₀, dA⟩`.
  have hαinv (g : G) :=
    Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hc g)
  have hα (p : P₀) (ξ : GroupLieAlgebra I G) :=
    Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA p ξ) (c₁ - c₀)
  have hbasic : mextDerivₗ I' 1 (SmoothForm.mapCoeff (F := E)
      (LinearMap.toContinuousLinearMap (c₁ - c₀)) A) ∈ basicForms I G I' P₀ ℝ 2 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff]
    exact mapCoeff_mextDerivₗ_mem_basicForms_of_connection hc hAinv hA
  rw [h.gaussManinTransport_basicClass hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hσ hσinv
    hαinv hα, basicCohomology.transgression_def hαinv hα hbasic
    (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) _)]
  simp only [SmoothForm.mextDerivₗ_mapCoeff]

end GaussManin

end Transport

end IsMomentMap

end SmoothTwoForm

end TauCeti
