/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.Topology.Connected.PathConnected

/-!
# Periods of closed `1`-forms on the first singular homology group

A closed `C¹` `1`-form `φ` with local primitives (`TauCeti.HasLocalPrimitives`)—in particular,
any closed `C¹` `1`-form on a finite-dimensional Hausdorff smooth manifold with complete
coefficients, by the Poincaré lemma—can be integrated along every singular `1`-simplex, read as a
continuous path (`TauCeti.pathClassIntegral`), and hence along every singular `1`-chain. The
integral is additive under concatenation of paths, so it vanishes on the boundaries of singular
`2`-simplices and descends to a homomorphism `TauCeti.homologyPeriodHom φ` from the first singular
homology group `H₁(M; ℤ)` to the coefficients. If `φ` is not a closed `C¹` form or lacks local
primitives, `TauCeti.homologyPeriodHom φ` defaults to `0` (`TauCeti.homologyPeriodHom_undef`,
`TauCeti.homologyPeriodHom_eq_zero_of_not_hasLocalPrimitives`).

Unlike the period homomorphism `TauCeti.periodHom φ x` on the fundamental group, it needs no base
point, and it recovers the periods on loops at every base point: the period homomorphism factors
as `π₁(M, x) → H₁(M; ℤ) → F` through the Hurewicz map (`TauCeti.homologyPeriodHom_hurewicz₁`).
For a path-connected manifold, where the Hurewicz map identifies `H₁(M; ℤ)` with the
abelianization of `π₁(M, x)`, this determines `homologyPeriodHom φ`
(`TauCeti.homologyPeriodHom_hurewiczHomologyAddEquiv`). The periods are natural: the periods of
the pullback `f^* θ` along a `C²` map `f` are those of `θ` composed with the induced map
`f_* : H₁(M; ℤ) → H₁(M'; ℤ)` (`TauCeti.homologyPeriodHom_singularHomologyMap`), and they commute
with continuous linear maps of the coefficients (`TauCeti.homologyPeriodHom_mapCoeff`).

For smooth real forms the homomorphism only depends on the de Rham class, and it determines the
class, with no connectedness assumption: `TauCeti.deRhamCohomology.homologyPeriod` is an injective
linear map from `H¹_dR(M)` to the homomorphisms `H₁(M; ℤ) → ℝ`. A closed form with vanishing periods
has a primitive on each path component, the integral from a base point of the component
(`TauCeti.exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero`, for any coefficients).

The singular chains are those of `TopCat.of M` in `TopCat.{0}`, so `M` and the coefficients live
in `Type`.

## Main declarations

* `TauCeti.homologyPeriodHom φ`: the integral of a closed `C¹` `1`-form on singular `1`-cycles, as
  a homomorphism from `H₁(M; ℤ)` to the coefficients (meaningful when `φ` has local primitives,
  and `0` otherwise).
* `TauCeti.homologyPeriodHom_homologyπ`: its value on the class of a cycle `Σ nᵢ σᵢ` is
  `Σ nᵢ ∫_{σᵢ} φ`.
* `TauCeti.homologyPeriodHom_hurewicz₁`: the period of a loop is the value on its Hurewicz class.
* `TauCeti.pathIntegral_eq_zero_of_loopClass_eq_zero`: the line integral along a `C¹` loop whose
  class in `H₁(M; ℤ)` vanishes is zero.
* `TauCeti.homologyPeriodHom_mextDeriv`: exact forms have vanishing periods, for any coefficients.
* `TauCeti.homologyPeriodHom_mapCoeff`: the periods commute with continuous linear maps of the
  coefficients.
* `TauCeti.IsPrimitiveOn.eventually_exists_path_pathClassIntegral_eq_sub`: near a point where a
  closed `1`-form has a primitive `g`, paths from the point integrate the form to the change of `g`.
* `TauCeti.exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero`: a closed `1`-form whose periods on
  `H₁(M; ℤ)` vanish is exact.
* `TauCeti.homologyPeriodHom_singularHomologyMap`: naturality of the periods under pullback.
* `TauCeti.mem_exactForms_one_iff_homologyPeriodHom_eq_zero`: a closed smooth real `1`-form is
  exact exactly when its periods on `H₁(M; ℤ)` vanish.
* `TauCeti.deRhamCohomology.homologyPeriod`: the periods of de Rham classes on `H₁(M; ℤ)`, an
  injective linear map.

## References

* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (the homomorphism of periods
  `H₁(M; ℤ) → ℝ`).
* Allen Hatcher, *Algebraic Topology*, Theorem 2A.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.HurewiczOne TauCeti.TopCat
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} {M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ ψ : RoughForm I M F 1}

section C1

variable [IsManifold I 1 M]

variable (φ) in
/-- The **period homomorphism on singular homology** of a `1`-form `φ`: the integral of `φ` on
singular `1`-cycles of `M`, as a homomorphism from `H₁(M; ℤ)` to the coefficients. A singular
`1`-simplex is integrated as the continuous path it traces (`TauCeti.pathClassIntegral`). It is
meaningful for closed `C¹` forms with local primitives (`TauCeti.HasLocalPrimitives`, automatic via
the Poincaré lemma on finite-dimensional Hausdorff smooth manifolds with complete coefficients), and
defaults to `0` otherwise (`TauCeti.homologyPeriodHom_undef`,
`TauCeti.homologyPeriodHom_eq_zero_of_not_hasLocalPrimitives`). -/
def homologyPeriodHom : ((singularChains ℤ).obj (.of M)).homology 1 →+ F :=
  (H₁.liftPathClass ℤ (X := .of M) (f := fun q ↦ pathClassIntegral φ q)
    fun p q ↦ pathClassIntegral_trans p q).comp (H₁AddEquivHomology ℤ (.of M)).symm.toAddMonoidHom

/-- The period on the class of a cycle, given in the explicit description `H₁` of the first
homology group. -/
theorem homologyPeriodHom_H₁AddEquivHomology_mk (c : cycles₁ ℤ (.of M)) :
    homologyPeriodHom φ (H₁AddEquivHomology ℤ (.of M) (H₁.mk c)) =
      chainsDesc (fun s ↦ pathClassIntegral φ (.mk (path₁ s)))
        (c : ((singularChains ℤ).obj (.of M)).X 1) := by
  rw [homologyPeriodHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, H₁.liftPathClass_mk (fun p q ↦ pathClassIntegral_trans p q)]

/-- The period on the homology class of a cycle `Σ nᵢ σᵢ` is `Σ nᵢ ∫_{σᵢ} φ`. -/
@[simp]
theorem homologyPeriodHom_homologyπ (z : ((singularChains ℤ).obj (.of M)).cycles 1) :
    homologyPeriodHom φ ((((singularChains ℤ).obj (.of M)).homologyπ 1).hom z) =
      chainsDesc (fun s ↦ pathClassIntegral φ (.mk (path₁ s)))
        ((((singularChains ℤ).obj (.of M)).iCycles 1).hom z) := by
  have hz : (((singularChains ℤ).obj (.of M)).iCycles 1).hom z ∈ cycles₁ ℤ (.of M) :=
    mem_cycles₁ congr($(((singularChains ℤ).obj (.of M)).iCycles_d 1 0).hom z)
  rw [← H₁AddEquivHomology_mk ⟨_, hz⟩ z rfl, homologyPeriodHom_H₁AddEquivHomology_mk]

/-- The period on the homology class of a loop is the integral along the loop. -/
theorem homologyPeriodHom_loopClass {x : M} (γ : Path x x) :
    homologyPeriodHom φ (H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) γ)) =
      pathClassIntegral φ (.mk γ) := by
  rw [homologyPeriodHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, H₁.liftPathClass_loopClass (fun p q ↦ pathClassIntegral_trans p q)]

/-- **The periods factor through `H₁(M; ℤ)`**: the period of a loop class `g` at any base point is
the value of `homologyPeriodHom φ` on the Hurewicz class of `g`. -/
theorem homologyPeriodHom_hurewicz₁ {x : M} (g : FundamentalGroup M x) :
    homologyPeriodHom φ
        (H₁AddEquivHomology ℤ (.of M) (Multiplicative.toAdd (hurewicz₁ ℤ (.of M) x g))) =
      periodHom φ x (Additive.ofMul g) := by
  obtain ⟨p⟩ := g
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [periodHom_apply, toMul_ofMul]
  refine (congrArg (fun h ↦ homologyPeriodHom φ (H₁AddEquivHomology ℤ _ (Multiplicative.toAdd h)))
    (hurewicz₁_mk (X := .of M) γ)).trans ?_
  rw [toAdd_ofAdd, homologyPeriodHom_loopClass]

/-- On a path-connected manifold, `homologyPeriodHom φ` is the period homomorphism at `x`
transported along the Hurewicz isomorphism from the abelianization of `π₁(M, x)`. -/
theorem homologyPeriodHom_hurewiczHomologyAddEquiv [PathConnectedSpace M] {x : M}
    (g : FundamentalGroup M x) :
    homologyPeriodHom φ (hurewiczHomologyAddEquiv (X := .of M) x (.refl ℤ)
        (Additive.ofMul (Group.Abelianization.of g))) =
      periodHom φ x (Additive.ofMul g) := by
  rw [hurewiczHomologyAddEquiv_apply, hurewiczAb_ofMul_of, homologyPeriodHom_hurewicz₁]

/-- A homomorphism out of `H₁(M; ℤ)` is `homologyPeriodHom φ` once it is given on the classes of
cycles by a linear map on singular `1`-chains which integrates `φ` along each singular
`1`-simplex. -/
private theorem homologyPeriodHom_eq_of_simplexChain
    {g : ((singularChains ℤ).obj (.of M)).homology 1 →+ F}
    (L : ((singularChains ℤ).obj (.of M)).X 1 →ₗ[ℤ] F)
    (hg : ∀ c : cycles₁ ℤ (.of M), g (H₁AddEquivHomology ℤ (.of M) (H₁.mk c)) = L c)
    (hL : ∀ s, L (simplexChain s 1) = pathClassIntegral φ (.mk (path₁ s))) :
    homologyPeriodHom φ = g :=
  homology_one_addMonoidHom_ext fun c ↦ by
    rw [homologyPeriodHom_H₁AddEquivHomology_mk, hg]
    refine LinearMap.congr_fun (singularChains_linearMap_ext fun s ↦ ?_) _
    rw [chainsDesc_simplexChain_one, hL]

/-- The periods of a real multiple of a form are the multiples of its periods. -/
@[simp]
theorem homologyPeriodHom_smul (a : ℝ) :
    homologyPeriodHom (a • φ) = a • homologyPeriodHom φ :=
  homologyPeriodHom_eq_of_simplexChain (a • chainsDesc fun s ↦ pathClassIntegral φ (.mk (path₁ s)))
    (fun c ↦ by
      rw [AddMonoidHom.smul_apply, homologyPeriodHom_H₁AddEquivHomology_mk, LinearMap.smul_apply])
    fun s ↦ by rw [LinearMap.smul_apply, chainsDesc_simplexChain_one, pathClassIntegral_smul]

/-- The periods of a `1`-form which is not a closed `C¹` form are `0` by convention. -/
theorem homologyPeriodHom_undef (h : ¬(IsSmoothForm I 1 φ ∧ mextDeriv φ = 0)) :
    homologyPeriodHom φ = 0 :=
  homology_one_addMonoidHom_ext fun c ↦ by
    rw [homologyPeriodHom_H₁AddEquivHomology_mk, AddMonoidHom.zero_apply]
    refine LinearMap.congr_fun (singularChains_linearMap_ext (L' := 0) fun s ↦ ?_) _
    rw [chainsDesc_simplexChain_one, pathClassIntegral_undef h, LinearMap.zero_apply]

/-- The periods of a `1`-form without local primitives are `0` by convention. -/
theorem homologyPeriodHom_eq_zero_of_not_hasLocalPrimitives (h : ¬HasLocalPrimitives φ) :
    homologyPeriodHom φ = 0 :=
  homology_one_addMonoidHom_ext fun c ↦ by
    rw [homologyPeriodHom_H₁AddEquivHomology_mk, AddMonoidHom.zero_apply]
    refine LinearMap.congr_fun (singularChains_linearMap_ext (L' := 0) fun s ↦ ?_) _
    rw [chainsDesc_simplexChain_one, pathClassIntegral_eq_zero_of_not_hasLocalPrimitives h,
      LinearMap.zero_apply]

/-- The periods of the zero form vanish. -/
@[simp]
theorem homologyPeriodHom_zero : homologyPeriodHom (0 : RoughForm I M F 1) = 0 := by
  simpa using homologyPeriodHom_smul (φ := (0 : RoughForm I M F 1)) 0

/-- Integrals of a form with vanishing periods on singular homology along two paths with the same
endpoints agree. -/
private theorem pathClassIntegral_mk_eq_of_homologyPeriodHom_eq_zero
    (h : homologyPeriodHom φ = 0) {a a' y : M} (e : a = a') (p : Path a y) (q : Path a' y) :
    pathClassIntegral φ (.mk p) = pathClassIntegral φ (.mk q) := by
  subst e
  have hl := homologyPeriodHom_loopClass (φ := φ) (p.trans q.symm)
  rw [h, AddMonoidHom.zero_apply, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, pathClassIntegral_trans, pathClassIntegral_symm,
    ← sub_eq_add_neg] at hl
  exact sub_eq_zero.mp hl.symm

end C1

section C2

variable [IsManifold I 2 M]

/-- **Stokes' theorem on singular `1`-chains.** The integral of `dψ` along a singular `1`-chain is
the evaluation of the `0`-form `ψ` on its boundary. -/
theorem chainsDesc_pathClassIntegral_mextDeriv {ψ : RoughForm I M F 0} (hψ : IsSmoothForm I 2 ψ) :
    chainsDesc (fun s ↦ pathClassIntegral (mextDeriv ψ) (.mk (path₁ s))) =
      chainsDesc (fun v ↦ ψ (_root_.TopCat.toSSetObj₀Equiv v) 0) ∘ₗ
        (((singularChains ℤ).obj (.of M)).d 1 0).hom :=
  singularChains_linearMap_ext fun s ↦ by
    -- Expand the boundary of `s` into its two vertices and evaluate the chain maps.
    rw [LinearMap.comp_apply, singularChains_d_simplexChain (n := 0), Fin.sum_univ_two]
    simp only [map_add, map_zsmul, chainsDesc_simplexChain_one]
    -- Both sides are the change of `ψ` between the endpoints of `s`.
    rw [toSSetObj₀Equiv_δ_zero, toSSetObj₀Equiv_δ_one, pathClassIntegral_mextDeriv hψ]
    simp [sub_eq_add_neg]

/-- **Exact forms have vanishing periods on singular homology.** The periods of the exterior
derivative of a `C²` function vanish. -/
theorem homologyPeriodHom_mextDeriv {ψ : RoughForm I M F 0} (hψ : IsSmoothForm I 2 ψ) :
    homologyPeriodHom (mextDeriv ψ) = 0 := by
  refine homology_one_addMonoidHom_ext fun c ↦ ?_
  rw [homologyPeriodHom_H₁AddEquivHomology_mk, AddMonoidHom.zero_apply,
    chainsDesc_pathClassIntegral_mextDeriv hψ, LinearMap.comp_apply, mem_cycles₁_iff.1 c.property,
    map_zero]

/-- Exact smooth real `1`-forms have vanishing periods on singular homology. -/
theorem homologyPeriodHom_eq_zero_of_mem_exactForms {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ exactForms I M 1) : homologyPeriodHom (φ : RoughForm I M ℝ 1) = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  rw [mextDerivₗ_apply]
  exact homologyPeriodHom_mextDeriv (ψ.isSmoothForm.of_le (by simp))

/-! ### Naturality under pullback -/

section Naturality

variable {E' H' : Type*} {M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [FiniteDimensional ℝ E'] [T2Space M'] [IsManifold I' ∞ M'] [CompleteSpace F]
  {θ : RoughForm I' M' F 1} {f : M → M'}

/-- **Naturality of the periods on singular homology.** For a closed `C¹` form `θ` and a `C²`
map `f`, the period of `θ` on the image `f_* c` of a class `c ∈ H₁(M; ℤ)` is the period of the
pullback `f^* θ` on `c`. -/
theorem homologyPeriodHom_singularHomologyMap (hf : ContMDiff I I' 2 f)
    (hθ : IsSmoothForm I' 1 θ) (hclosed : mextDeriv θ = 0)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriodHom θ (ContinuousMap.singularHomologyMap ℤ 1 ⟨f, hf.continuous⟩ c) =
      homologyPeriodHom (mpullback I I' f θ) c := by
  have h : (homologyPeriodHom θ).comp
      (ContinuousMap.singularHomologyMap ℤ 1 ⟨f, hf.continuous⟩).toAddMonoidHom =
      homologyPeriodHom (mpullback I I' f θ) := by
    refine homology_one_addMonoidHom_ext fun c ↦ ?_
    rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ContinuousMap.singularHomologyMap,
      homologyMap_H₁AddEquivHomology_mk, homologyPeriodHom_H₁AddEquivHomology_mk,
      homologyPeriodHom_H₁AddEquivHomology_mk, ← LinearMap.comp_apply]
    refine LinearMap.congr_fun (singularChains_linearMap_ext fun s ↦ ?_) _
    rw [LinearMap.comp_apply, singularChains_map_f_simplexChain, chainsDesc_simplexChain_one,
      chainsDesc_simplexChain_one, pathClassIntegral_mpullback hf hθ hclosed,
      ← Path.Homotopic.Quotient.mk_map]
    -- The pushed-forward simplex traces the image path; only the endpoints differ syntactically.
    refine pathClassIntegral_mk_eq_of_apply_eq _ _ fun t ↦ ?_
    conv_lhs => rw [← simplex₁_path₁ s]
    rw [toSSet_map_app_simplex₁, path₁_simplex₁_apply]
    -- Both sides are `f (path₁ s t)`.
    rfl
  exact DFunLike.congr_fun h c

end Naturality

end C2

section Poincare

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]

/-- **Null-homologous loops have zero periods.** Let `c` be a `C¹` curve whose restriction to
`[a, b]`, reparametrized affinely by `[0, 1]`, is a loop `γ` whose class in `H₁(M; ℤ)` vanishes.
Then the line integral of a closed `C¹` `1`-form along `c` from `a` to `b` is zero. -/
theorem pathIntegral_eq_zero_of_loopClass_eq_zero (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {a b : ℝ} {x : M}
    {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c ((b - a) * t + a))
    (h0 : H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) γ) = 0) :
    pathIntegral φ c a b = 0 := by
  have hc' : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ ↦ c ((b - a) * t + a) :=
    hc.comp (contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_id).add contDiff_const))
  have h := pathIntegral_comp_mul_add (hφ.of_le (by norm_num)) hc (b - a) a 0 1
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, ← pathClassIntegral_mk_eq_pathIntegral hφ
    hclosed hc'.contMDiffOn hγ, ← homologyPeriodHom_loopClass, h0, map_zero] at h
  exact h.symm

/-- The periods of a sum of closed `C¹` forms are the sums of their periods. -/
theorem homologyPeriodHom_add (hφ : IsSmoothForm I 1 φ) (hφc : mextDeriv φ = 0)
    (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) :
    homologyPeriodHom (φ + ψ) = homologyPeriodHom φ + homologyPeriodHom ψ :=
  homologyPeriodHom_eq_of_simplexChain (chainsDesc (fun s ↦ pathClassIntegral φ (.mk (path₁ s))) +
      chainsDesc (fun s ↦ pathClassIntegral ψ (.mk (path₁ s))))
    (fun c ↦ by
      rw [AddMonoidHom.add_apply, homologyPeriodHom_H₁AddEquivHomology_mk,
        homologyPeriodHom_H₁AddEquivHomology_mk, LinearMap.add_apply])
    fun s ↦ by
      rw [LinearMap.add_apply, chainsDesc_simplexChain_one, chainsDesc_simplexChain_one,
        pathClassIntegral_add hφ hφc hψ hψc]

/-- **The periods on singular homology are natural in the coefficients.** A continuous linear
map `L` of coefficient spaces carries the periods of a closed `C¹` form `φ` to the periods of the
form `L ∘ φ`. -/
theorem homologyPeriodHom_mapCoeff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) :
    homologyPeriodHom (RoughForm.mapCoeff L φ) = (L : F →+ G).comp (homologyPeriodHom φ) :=
  homologyPeriodHom_eq_of_simplexChain
    ((L : F →+ G).toIntLinearMap ∘ₗ chainsDesc fun s ↦ pathClassIntegral φ (.mk (path₁ s)))
    (fun c ↦ by
      rw [AddMonoidHom.comp_apply, homologyPeriodHom_H₁AddEquivHomology_mk, LinearMap.comp_apply,
        AddMonoidHom.coe_toIntLinearMap])
    fun s ↦ by
      rw [LinearMap.comp_apply, chainsDesc_simplexChain_one, AddMonoidHom.coe_toIntLinearMap,
        pathClassIntegral_mapCoeff L hφ hclosed, AddMonoidHom.coe_ofClass]

/-! ### Periods of de Rham classes on singular homology -/

/-- **Paths along a local primitive.** If `g` is a primitive of a closed `C¹` `1`-form `φ` on an
open set containing `x`, then every point `y` near `x` is joined to `x` by a path along which the
integral of `φ` is `g y - g x`. -/
theorem IsPrimitiveOn.eventually_exists_path_pathClassIntegral_eq_sub (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {g : M → F} {U : Set M} (hgU : IsPrimitiveOn φ g U) {x : M}
    (hxU : x ∈ U) : ∀ᶠ y in 𝓝 x, ∃ γ : Path x y, pathClassIntegral φ (.mk γ) = g y - g x := by
  filter_upwards [eventually_exists_contMDiff_curve (I := I) (n := 1)
    (hgU.isOpen.mem_nhds hxU)] with y ⟨c, hc, hc₀, hc₁, hcU⟩
  let γ : Path x y :=
    ⟨⟨fun t ↦ c t, hc.continuous.comp continuous_subtypeVal⟩, hc₀ 0 le_rfl, hc₁ 1 le_rfl⟩
  exact ⟨γ, pathClassIntegral_mk_eq_sub_of_isPrimitiveOn hφ hclosed hgU γ fun t ↦ hcU t⟩

/-- **Forms with vanishing periods on singular homology are exact.** A closed `C^r` `1`-form
(`1 ≤ r`) whose periods on `H₁(M; ℤ)` vanish is the exterior derivative of a `C^r` function. -/
theorem exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero {r : ℕ∞} (hr : 1 ≤ r)
    (hφ : IsSmoothForm I r φ) (hclosed : mextDeriv φ = 0) (h : homologyPeriodHom φ = 0) :
    ∃ ψ : RoughForm I M F 0, IsSmoothForm I r ψ ∧ mextDeriv ψ = φ := by
  have hφ₁ : IsSmoothForm I 1 φ := hφ.of_le (by exact_mod_cast hr)
  -- The primitive is the integral from a base point chosen in each path component.
  obtain ⟨b, hb, hbj⟩ := exists_pathComponent_representative (X := M)
  set f : M → F := fun y ↦ pathClassIntegral φ (.mk (hb y).somePath)
  refine exists_mextDeriv_eq_of_forall_eventuallyEq_add_const (f := f) fun x ↦ ?_
  -- Near `x`, `f` differs by a constant from a local primitive `g` of `φ`.
  obtain ⟨g, hg, U, hxU, hgU⟩ := exists_contMDiff_isPrimitiveOn hr hφ hclosed x
  refine ⟨g, f x - g x, hg.contMDiffAt, ?_, hgU.mextDeriv_eq x hxU⟩
  filter_upwards [hgU.eventually_exists_path_pathClassIntegral_eq_sub hφ₁ hclosed hxU]
    with y ⟨γ, hγ⟩
  simp only [f]
  rw [pathClassIntegral_mk_eq_of_homologyPeriodHom_eq_zero h (hbj ⟨γ⟩).symm (hb y).somePath
      ((hb x).somePath.trans γ), Path.Homotopic.Quotient.mk_trans, pathClassIntegral_trans, hγ]
  abel

/-- **Periods on singular homology detect exactness.** A closed smooth real `1`-form is exact
exactly when its periods on `H₁(M; ℤ)` vanish. -/
theorem mem_exactForms_one_iff_homologyPeriodHom_eq_zero {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ closedForms I M 1) :
    φ ∈ exactForms I M 1 ↔ homologyPeriodHom (φ : RoughForm I M ℝ 1) = 0 := by
  refine ⟨homologyPeriodHom_eq_zero_of_mem_exactForms, fun h ↦ ?_⟩
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero (r := ⊤) le_top
    φ.isSmoothForm ((mem_closedForms I φ).mp hφ) h
  rw [exactForms_succ]
  exact ⟨⟨ψ, hψ.mem_smoothBundleForms⟩, Subtype.ext ((mextDerivₗ_apply I 0 _).trans hdψ)⟩

namespace deRhamCohomology

/-- The periods on singular homology of closed smooth real `1`-forms, as a linear map. -/
private def homologyPeriodClosedForms :
    closedForms I M 1 →ₗ[ℝ] ((singularChains ℤ).obj (.of M)).homology 1 →+ ℝ where
  toFun φ := homologyPeriodHom (φ.val : RoughForm I M ℝ 1)
  map_add' φ ψ :=
    homologyPeriodHom_add (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property)
      (ψ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp ψ.property)
  map_smul' a _ := homologyPeriodHom_smul a

/-- Exact forms have vanishing periods on singular homology. -/
private theorem ker_mk_le_ker_homologyPeriodClosedForms :
    LinearMap.ker (mk I (M := M) 1) ≤ LinearMap.ker (homologyPeriodClosedForms (I := I)) := by
  intro φ hφ
  rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
  exact homologyPeriodHom_eq_zero_of_mem_exactForms hφ

/-- The **periods of a de Rham class on singular homology** in degree one: the homomorphism
`homologyPeriodHom` of any closed form representing it, as a linear map from `H¹_dR(M)` to the
homomorphisms `H₁(M; ℤ) → ℝ`. -/
def homologyPeriod :
    deRhamCohomology I M 1 →ₗ[ℝ] ((singularChains ℤ).obj (.of M)).homology 1 →+ ℝ :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I M 1)
    (M₂ := deRhamCohomology I M 1) (M₃ := ((singularChains ℤ).obj (.of M)).homology 1 →+ ℝ)
    (f := mk I (M := M) 1) (mk_surjective I 1)
    ⟨homologyPeriodClosedForms, ker_mk_le_ker_homologyPeriodClosedForms⟩

/-- The periods on singular homology of the class of a closed form are those of the form. -/
@[simp]
theorem homologyPeriod_mk (φ : closedForms I M 1) :
    homologyPeriod (mk I 1 φ) = homologyPeriodHom (φ.val : RoughForm I M ℝ 1) :=
  LinearMap.equivOfSurjective_apply _ _

/-- The periods of a de Rham class on the Hurewicz class of a loop class `g` are its periods
on `g`. -/
theorem homologyPeriod_hurewicz₁ (c : deRhamCohomology I M 1) {x : M} (g : FundamentalGroup M x) :
    homologyPeriod c
        (H₁AddEquivHomology ℤ (.of M) (Multiplicative.toAdd (hurewicz₁ ℤ (.of M) x g))) =
      period x c (Additive.ofMul g) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I 1 c
  rw [homologyPeriod_mk, period_mk, homologyPeriodHom_hurewicz₁]

/-- **De Rham classes of degree one are determined by their periods on singular homology.** -/
theorem homologyPeriod_injective :
    Function.Injective (homologyPeriod (I := I) (M := M)) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I 1 c
  rw [homologyPeriod_mk] at hc
  rw [mk_eq_zero_iff, mem_exactForms_one_iff_homologyPeriodHom_eq_zero φ.property]
  exact hc

end deRhamCohomology

end Poincare

end TauCeti
