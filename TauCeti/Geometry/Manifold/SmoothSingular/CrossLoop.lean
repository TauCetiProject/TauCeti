/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.Prism
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.HomotopyOperator

/-!
# Periods on the cross product of a class with a loop

Let `y ∈ H_n(M; ℤ)` be a singular homology class and let `γ` be a smooth loop of `N`, with class
`[γ] ∈ H₁(N; ℤ)`. This file computes the periods of closed forms on the cross product
`y × [γ] ∈ H_{n+1}(M × N; ℤ)`.

The shuffle product of a chain `c` of `M` with the `1`-simplex of `γ` is, up to the sign
`(-1) ^ (n + 1)`, the prism on `c` along the homotopy `(t, x) ↦ (x, γ t)`. If `c` is a smooth cycle
then so is this prism, and the integral of a closed form `φ` over it is the integral over `c` of
`h ((id × γ)^* φ)`, where `h` integrates over the interval. Hence

`⟨[φ], y × [γ]⟩ = (-1) ^ n ∫_c h ((id × γ)^* φ)` for `y = [c]`

(`TauCeti.closedFormHomologyPeriod_singularHomologyCrossBilinear_loopClass`). For a product form
the two signs cancel, and the period is the product of the periods of the two factors:

`⟨[pr₁^* θ ∧ pr₂^* β], y × [γ]⟩ = ⟨[θ], y⟩ ∫_γ β`

(`TauCeti.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_loopClass`). The last factor
is the period of `β` on `[γ]` (`TauCeti.closedFormHomologyPeriod_loopClass`). For the circuit class
of the circle `ℝ / pℤ` it is the integral of `β` over the circle
(`AddCircle.closedFormHomologyPeriod_fundamentalClass`,
`AddCircle.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass`).

## References

* A. Hatcher, *Algebraic Topology*, Theorem 2.10 (the prism operator) and Section 3.B (the cross
  product, computed on simplices by the shuffle product).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (the homotopy
  operator) and §5 (the Künneth formula in de Rham cohomology).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Convexity Opposite TauCeti.HurewiczOne
open scoped Manifold ContDiff Simplicial

namespace TauCeti

variable {E H E' H' : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {γ : ℝ → N}

/-! ### The shuffle product with a curve is a prism -/

section Prism

variable {τ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌} {n : ℕ}

/-- The `r`-th simplex of the prism on a smooth simplex `σ` of `M` along the homotopy
`(t, x) ↦ (x, γ t)` is the pair of the `r`-th degeneracy of `σ` and the degeneracy of the
`1`-simplex `τ` of `γ` which collapses the vertices up to `r` and the vertices after `r`. -/
private theorem ι_smoothSingularSubcomplexHomotopy_h_eq_μ
    (hτ : ∀ w, (TopCat.of N).toSSetObjEquiv _ τ w = γ (StdSimplex.homeomorphI w))
    {f g : M → M × N} (hf : ContMDiff I (I.prod J) ∞ f) (hg : ContMDiff I (I.prod J) ∞ g)
    (H : TopCat.Homotopy (TopCat.ofHom ⟨f, hf.continuous⟩) (TopCat.ofHom ⟨g, hg.continuous⟩))
    (hF : ContMDiff (𝓘(ℝ).prod I) (I.prod J) ∞ fun q : ℝ × M ↦ (q.2, γ q.1))
    (hH : ∀ q : unitInterval × M, (q.2, γ q.1) = H q) (σ : SmoothSimplex I M n)
    (r : Fin (n + 1)) :
    (smoothSingularSubcomplex (I.prod J) (M × N)).ι.app (op ⦋n + 1⦌)
      ((smoothSingularSubcomplexHomotopy hf hg H hF hH).toSimplicialObjectHomotopy.h r σ) =
    (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) (TopCat.of N)).app _
      (((TopCat.toSSet.obj (TopCat.of M)).σ r σ.val,
        (TopCat.toSSet.obj (TopCat.of N)).map (SSet.stdSimplex.objEquiv
              (SSet.stdSimplex.objMk₁.{0} r.succ.castSucc)).op τ) :
            (TopCat.toSSet.obj (TopCat.of M) ⊗ TopCat.toSSet.obj (TopCat.of N)) _⦋n + 1⦌) := by
  apply ((TopCat.of (M × N)).toSSetObjEquiv _).injective
  ext w : 1
  obtain ⟨x, rfl⟩ := (fullSimplexEquivStdSimplex (n + 1)).surjective w
  have h₁ : (TopCat.of M).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of M)).σ r σ.val)
      (fullSimplexEquivStdSimplex (n + 1) x) =
      SmoothSimplex.toContinuousMap (I := I)
        ((smoothSingularSubcomplex I M : SSet).σ r σ) x := by
    rw [SmoothSimplex.toContinuousMap_apply]
    -- The degeneracies of the subcomplex are those of the singular complex.
    rfl
  rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
  refine (SmoothSimplex.toContinuousMap_apply (I := I.prod J) _ x).symm.trans
    ((toContinuousMap_smoothSingularSubcomplexHomotopy_h_app hf hg H hF hH _ _ x).trans
    ((TopCat.toSSetObjEquiv_μ_apply (X := TopCat.of M) (Y := TopCat.of N) _ _ _).trans
      (Prod.ext h₁ ?_)).symm)
  refine (TopCat.toSSetObjEquiv_naturality_apply _ _ _).trans ((hτ _).trans (congrArg γ ?_))
  exact (StdSimplex.homeomorphI_apply_coe _).trans (simplexMapAmbient_coe_apply _ x 0).symm

/-- **The shuffle product with a curve is a prism.** For a smooth curve `γ` of `N` with
`1`-simplex `τ`, the prism on a smooth `n`-chain `c` of `M` along the homotopy
`(t, x) ↦ (x, γ t)` is `(-1) ^ (n + 1)` times the shuffle product of `c` with `τ`. -/
theorem chainComplexMap_ι_smoothSingularChainHomotopyOfRealProd_eq_singularChainsCross
    {k : Type} [CommRing k]
    (hτ : ∀ w, (TopCat.of N).toSSetObjEquiv _ τ w = γ (StdSimplex.homeomorphI w))
    (hF : ContMDiff (𝓘(ℝ).prod I) (I.prod J) ∞ fun q : ℝ × M ↦ (q.2, γ q.1)) {f g : M → M × N}
    (h₀ : ∀ x, (x, γ 0) = f x) (h₁ : ∀ x, (x, γ 1) = g x)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of k k)).X n) :
    ((SSet.chainComplexMap (smoothSingularSubcomplex (I.prod J) (M × N)).ι
        (ModuleCat.of k k)).f (n + 1)).hom
      (((hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of k k)).hom n (n + 1)).hom c) =
      (-1 : ℤ) ^ (n + 1) • TopCat.singularChainsCross k (TopCat.of M) (TopCat.of N) n 1 (n + 1) rfl
        (((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of k k)).f n).hom c)
        (simplexChain τ 1) := by
  let L : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of k k)).X n ⟶
      ((singularChains k).obj (TopCat.of (M × N))).X (n + 1) :=
    ModuleCat.ofHom (((-1 : ℤ) ^ (n + 1) • (TopCat.singularChainsCross k (TopCat.of M)
      (TopCat.of N) n 1 (n + 1) rfl).flip (simplexChain τ 1)) ∘ₗ
        ((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of k k)).f n).hom)
  suffices h : (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of k k)).hom n (n + 1) ≫
      (SSet.chainComplexMap (smoothSingularSubcomplex (I.prod J) (M × N)).ι
        (ModuleCat.of k k)).f (n + 1) = L from congrArg (fun f ↦ f.hom c) h
  -- Both sides are linear in the chain, so it suffices to compare them on a smooth simplex `σ`.
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine Eq.trans ?_ (congrArg (fun a ↦ (-1 : ℤ) ^ (n + 1) • TopCat.singularChainsCross k
    (TopCat.of M) (TopCat.of N) n 1 (n + 1) rfl a (simplexChain τ 1))
      (chainComplexMap_ι_f_ιChainComplex _ σ 1)).symm
  rw [TopCat.singularChainsCross_simplexChain_one,
    ContMDiff.smoothSingularChainHomotopyOfRealProd_hom, smoothSingularChainHomotopy_def,
    SSet.Homotopy.ιChainComplex_chainComplexMap_hom_assoc]
  simp only [Preadditive.neg_comp, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f]
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  -- The `r`-th terms agree: the shuffle sign is `(-1) ^ (n + r)` and the prism sign `-(-1) ^ r`.
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_smul, ← neg_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg (simplexChain · 1)
    (ι_smoothSingularSubcomplexHomotopy_h_eq_μ hτ _ _ _ _ _ σ r))
  rw [← pow_add, show n + 1 + (n + (r : ℕ)) = 2 * n + (r + 1) by ring, pow_add, pow_mul]
  simp [pow_succ]

end Prism

/-! ### Periods on the cross product with a loop -/

variable {x : N} {ℓ : Path x x} {n : ℕ}

/-- The cross product of the class of a smooth cycle `z` with the class of a smooth loop `ℓ` is
`(-1) ^ (n + 1)` times the class of any smooth cycle lying over the prism on `z` along
`(t, x) ↦ (x, ℓ t)`. -/
private theorem singularHomologyCrossBilinear_loopClass_eq_zsmul
    (hℓ : ∀ t : unitInterval, ℓ t = γ t)
    (hF : ContMDiff (𝓘(ℝ).prod I) (I.prod J) ∞ fun q : ℝ × M ↦ (q.2, γ q.1)) {f g : M → M × N}
    (h₀ : ∀ x, (x, γ 0) = f x) (h₁ : ∀ x, (x, γ 1) = g x)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles n)
    (b : ((smoothSingularSubcomplex (I.prod J) (M × N) : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).cycles (n + 1))
    (hb : (((smoothSingularSubcomplex (I.prod J) (M × N) : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).iCycles (n + 1)).hom b =
      ((hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of ℤ ℤ)).hom n (n + 1)).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).iCycles n).hom z)) :
    TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) n 1 (n + 1) rfl
        ((SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ) n).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex
            (ModuleCat.of ℤ ℤ)).homologyπ n).hom z))
        (H₁AddEquivHomology ℤ (TopCat.of N) (loopClass ℤ (X := TopCat.of N) ℓ)) =
      (-1 : ℤ) ^ (n + 1) •
        (SSet.homologyMap (smoothSingularSubcomplex (I.prod J) (M × N)).ι
          (ModuleCat.of ℤ ℤ) (n + 1)).hom
          ((((smoothSingularSubcomplex (I.prod J) (M × N) : SSet).chainComplex
            (ModuleCat.of ℤ ℤ)).homologyπ (n + 1)).hom b) := by
  let ζ := ((singularChains ℤ).obj (TopCat.of N)).moduleCatCyclesMk _ 0
    (ChainComplex.next_nat_succ 0)
    (mem_cycles₁_iff.1 (pathChain_mem_cycles₁ ℤ (X := TopCat.of N) ℓ))
  have hζ : ((singularChains ℤ).obj (TopCat.of N)).iCycles 1 ζ =
      simplexChain (TopCat.simplex₁ (X := TopCat.of N) ℓ.toContinuousMap) 1 :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  rw [H₁AddEquivHomology_loopClass _ ζ hζ]
  have hτ (w) : (TopCat.of N).toSSetObjEquiv _ (TopCat.simplex₁ (X := TopCat.of N)
      ℓ.toContinuousMap) w = γ (StdSimplex.homeomorphI w) := by
    rw [TopCat.toSSetObjEquiv_simplex₁]
    exact hℓ _
  let ιM := SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)
  let ιP := SSet.chainComplexMap (smoothSingularSubcomplex (I.prod J) (M × N)).ι (ModuleCat.of ℤ ℤ)
  have hz := congrArg (fun u ↦ u.hom z) (HomologicalComplex.homologyπ_naturality ιM n)
  have hb' := congrArg (fun u ↦ u.hom b) (HomologicalComplex.homologyπ_naturality ιP (n + 1))
  refine (congrArg (fun a ↦ TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) n 1
    (n + 1) rfl a (((singularChains ℤ).obj (TopCat.of N)).homologyπ 1 ζ)) hz).trans ?_
  refine (TopCat.singularHomologyCrossBilinear_homologyπ (k := ℤ) (X := TopCat.of M)
    (Y := TopCat.of N) (n := n + 1) rfl ((HomologicalComplex.cyclesMap ιM n).hom z) ζ
    ((-1 : ℤ) ^ (n + 1) • (HomologicalComplex.cyclesMap ιP (n + 1)).hom b) ?_).trans
      ((map_zsmul _ _ _).trans (congrArg _ hb'.symm))
  -- Both cycles lie over the shuffle product of `z` with the `1`-simplex of `ℓ`.
  have e₁ := congrArg (fun u ↦ u.hom z) (HomologicalComplex.cyclesMap_i ιM n)
  have e₂ := congrArg (fun u ↦ u.hom b) (HomologicalComplex.cyclesMap_i ιP (n + 1))
  rw [hζ]
  refine (map_zsmul (HomologicalComplex.iCycles ((singularChains ℤ).obj
    (TopCat.of (M × N))) (n + 1)).hom _ _).trans ?_
  refine (congrArg _ (e₂.trans ((congrArg _ hb).trans
    (chainComplexMap_ι_smoothSingularChainHomotopyOfRealProd_eq_singularChainsCross
      hτ hF _ _ _)))).trans ?_
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact congrArg (fun a ↦ TopCat.singularChainsCross ℤ (TopCat.of M) (TopCat.of N) n 1
    (n + 1) rfl a (simplexChain _ 1)) e₁.symm

variable [FiniteDimensional ℝ E'] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]

/-- **The period of a one-form on a loop is its line integral.** For a closed one-form `β` of `N`
and a smooth loop `ℓ`, the period of `β` on the class of `ℓ` is the integral of `β` along `ℓ`. -/
theorem closedFormHomologyPeriod_loopClass (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (hℓ : ∀ t : unitInterval, ℓ t = γ t) (β : closedForms J N 1) :
    closedFormHomologyPeriod β
        (H₁AddEquivHomology ℤ (TopCat.of N) (loopClass ℤ (X := TopCat.of N) ℓ)) =
      pathIntegral β.val.val γ 0 1 := by
  have hγ₀₁ : γ 1 = γ 0 := by
    simpa using (hℓ 1).symm.trans ((ℓ.target.trans ℓ.source.symm).trans (hℓ 0))
  -- The smooth simplex of `γ` is a cycle lying over the `1`-simplex of `ℓ`.
  have hd : (((smoothSingularSubcomplex J N : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0).hom
      (((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (SmoothSimplex.ofCurve hγ)).hom 1) = 0 := by
    rw [← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
    simp [Fin.sum_univ_two, hγ₀₁]
  let b := ((smoothSingularSubcomplex J N : SSet).chainComplex (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk
    _ 0 (ChainComplex.next_nat_succ 0) hd
  have hb : (((smoothSingularSubcomplex J N : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).iCycles 1).hom b = _ := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  let ιN := SSet.chainComplexMap (smoothSingularSubcomplex J N).ι (ModuleCat.of ℤ ℤ)
  have hsimplex : (SmoothSimplex.ofCurve hγ).val =
      TopCat.simplex₁ (X := TopCat.of N) ℓ.toContinuousMap := by
    rw [SmoothSimplex.coe_ofCurve]
    exact congrArg _ (ContinuousMap.ext fun t ↦ (hℓ t).symm)
  rw [H₁AddEquivHomology_loopClass _ ((HomologicalComplex.cyclesMap ιN 1).hom b)
    ((congrArg (fun u ↦ u.hom b) (HomologicalComplex.cyclesMap_i ιN 1)).trans
      ((congrArg _ hb).trans ((chainComplexMap_ι_f_ιChainComplex _ _ 1).trans
        (congrArg (simplexChain · 1) hsimplex))))]
  refine (congrArg (closedFormHomologyPeriod β) (congrArg (fun u ↦ u.hom b)
    (HomologicalComplex.homologyπ_naturality ιN 1)).symm).trans ?_
  refine (closedFormHomologyPeriod_homologyMap_ι_homologyπ β b).trans ?_
  rw [hb, integrationCochain_ιChainComplex, one_smul, SmoothSimplex.integral_ofCurve]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- **The periods on the cross product with a loop.** Let `z` be a smooth `n`-cycle of `M` and let
`ℓ` be a smooth loop of `N`. The period of a closed `(n + 1)`-form `φ` of `M × N` on `[z] × [ℓ]` is
`(-1) ^ n` times the integral over `z` of the form obtained by pulling `φ` back along
`(x, t) ↦ (x, ℓ t)` and integrating over `t ∈ [0, 1]`. -/
theorem closedFormHomologyPeriod_singularHomologyCrossBilinear_loopClass
    (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (hℓ : ∀ t : unitInterval, ℓ t = γ t)
    (φ : closedForms (I.prod J) (M × N) (n + 1))
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles n) :
    closedFormHomologyPeriod φ
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) n 1 (n + 1) rfl
          ((SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ) n).hom
            ((((smoothSingularSubcomplex I M : SSet).chainComplex
              (ModuleCat.of ℤ ℤ)).homologyπ n).hom z))
          (H₁AddEquivHomology ℤ (TopCat.of N) (loopClass ℤ (X := TopCat.of N) ℓ))) =
      (-1) ^ n * (integrationCochain (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) (I.prod J)
        (fun q : M × Icc (0 : ℝ) 1 ↦ (q.1, γ q.2)) φ.val.val))).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).iCycles n).hom
          z) := by
  have hF : ContMDiff (𝓘(ℝ).prod I) (I.prod J) ∞ fun q : ℝ × M ↦ (q.2, γ q.1) :=
    contMDiff_snd.prodMk (hγ.comp contMDiff_fst)
  have h₁ (y : M) : (y, γ 1) = (y, γ 0) := by
    simpa using congrArg (Prod.mk y) ((hℓ 1).symm.trans ((ℓ.target.trans ℓ.source.symm).trans
      (hℓ 0)))
  let P := hF.smoothSingularChainHomotopyOfRealProd (f := fun y ↦ (y, γ 0)) (fun _ ↦ rfl) h₁
    (ModuleCat.of ℤ ℤ)
  -- The two ends of the homotopy agree, so the prism on the cycle `z` is a cycle `b`.
  have hd : (((smoothSingularSubcomplex (I.prod J) (M × N) : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).d (n + 1) n).hom ((P.hom n (n + 1)).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).iCycles n).hom z)) = 0 := by
    have h := congrArg (fun u ↦ u.hom z) (Homotopy.iCycles_comp_hom_comp_d P n)
    rw [ChainComplex.prev, sub_self] at h
    exact h
  have hb := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ n)
    (hx := hd)
  refine (congrArg (closedFormHomologyPeriod φ)
    (singularHomologyCrossBilinear_loopClass_eq_zsmul hℓ hF _ _ z _ hb)).trans ?_
  refine (map_zsmul (closedFormHomologyPeriod φ) _ _).trans ?_
  refine (congrArg _ (closedFormHomologyPeriod_homologyMap_ι_homologyπ φ _)).trans ?_
  -- Integrals over the prism are integrals over the cycle of the homotopy operator, up to sign.
  have hprism := integrationCochain_smoothSingularChainHomotopyOfRealProd_hom_iCycles (R := ℤ)
    hF (f := fun y ↦ (y, γ 0)) (fun _ ↦ rfl) h₁ (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms _ _).mp φ.property) z
  rw [hb, hprism, zsmul_eq_mul]
  push_cast
  ring

/-- **The period of a product form on the cross product with a loop.** For closed forms `θ` of
degree `n` on `M` and `β` of degree one on `N`, a class `y ∈ H_n(M; ℤ)` and a smooth loop `ℓ` of
`N`, the period of `pr₁^* θ ∧ pr₂^* β` on `y × [ℓ]` is the product of the period of `θ` on `y` and
the integral of `β` along `ℓ`. -/
theorem closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_loopClass
    (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (hℓ : ∀ t : unitInterval, ℓ t = γ t)
    (θ : closedForms I M n) (β : closedForms J N 1)
    (y : ((singularChains ℤ).obj (TopCat.of M)).homology n) :
    closedFormHomologyPeriod
        ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 θ.property)
          (SmoothForm.mem_closedForms_iff_isClosed.1 β.property)⟩
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) n 1 (n + 1) rfl y
          (H₁AddEquivHomology ℤ (TopCat.of N) (loopClass ℤ (X := TopCat.of N) ℓ))) =
      closedFormHomologyPeriod θ y * pathIntegral β.val.val γ 0 1 := by
  -- Represent `y` by a smooth cycle `z`.
  obtain ⟨z, rfl⟩ : ∃ z : ((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).cycles n, (SSet.homologyMap (smoothSingularSubcomplex I M).ι
        (ModuleCat.of ℤ ℤ) n).hom ((((smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).homologyπ n).hom z) = y := by
    obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _
      ((smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) n).inv.hom y)
    refine ⟨z, ?_⟩
    rw [← smoothSingularHomologyIso_hom, hz]
    exact Iso.inv_hom_id_apply (smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) n) y
  refine (closedFormHomologyPeriod_singularHomologyCrossBilinear_loopClass hγ hℓ _ z).trans ?_
  rw [homotopyOperator_mpullback_wedge_mpullback_fst_snd hγ, integrationCochain_smul,
    closedFormHomologyPeriod_homologyMap_ι_homologyπ]
  -- The two signs `(-1) ^ n` cancel.
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul]
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (pathIntegral β.val.val γ 0 1 * (integrationCochain θ.val.val).hom
    ((((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).iCycles n).hom z)) * hs

end TauCeti

/-! ### The circuit class of a circle -/

namespace AddCircle

open TauCeti

variable (p : ℝ) [Fact (0 < p)]

/-- The circuit `t ↦ [t p]` is a smooth curve. -/
private theorem contMDiff_coe_mul :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ ↦ ((p * t : ℝ) : AddCircle p) :=
  (AddCircle.isLocalDiffeomorph_coe p ∞).contMDiff.comp (contMDiff_const.mul contMDiff_id)

omit [Fact (0 < p)] in
/-- The loop of the circuit class is the circuit `t ↦ [t p]`. -/
private theorem zsmulLoop_zero_one_apply (t : unitInterval) :
    zsmulLoop p 0 1 t = ((p * (t : ℝ) : ℝ) : AddCircle p) := by
  rw [zsmulLoop_zero_apply_eq_coe, Int.cast_one, one_mul]

/-- The line integral of a one-form along the circuit `t ↦ [t p]` is its integral over the
circle. -/
private theorem pathIntegral_coe_mul_eq_integralTopForm (β : SmoothForm 𝓘(ℝ) (AddCircle p) ℝ 1) :
    pathIntegral β.val (fun t : ℝ ↦ ((p * t : ℝ) : AddCircle p)) 0 1 =
      integralTopForm (AddCircle.orientation p) β.val := by
  have hc : IsCompact (_root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) β.val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have h := pathIntegral_comp_of_contDiff (β.isSmoothForm.of_le (by simp))
    ((AddCircle.isLocalDiffeomorph_coe p ∞).contMDiff.of_le (by simp)) (σ := fun t ↦ p * t)
    (contDiff_const.mul contDiff_id) 0 1
  rw [← pathIntegral_coe_add_period_eq_integralTopForm p
    (β.isSmoothForm.integrableTopForm hc (Module.Basis.singleton (Fin 1) ℝ)) 0, zero_add]
  simpa [Function.comp_def] using h

/-- **The period of a one-form on the circuit class is its integral over the circle.** -/
theorem closedFormHomologyPeriod_fundamentalClass (β : closedForms 𝓘(ℝ) (AddCircle p) 1) :
    closedFormHomologyPeriod β (fundamentalClass p) =
      integralTopForm (AddCircle.orientation p) β.val.val := by
  rw [fundamentalClass_def, closedFormHomologyPeriod_loopClass (contMDiff_coe_mul p)
    (zsmulLoop_zero_one_apply p), pathIntegral_coe_mul_eq_integralTopForm]

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {n : ℕ}

/-- **Periods on the product with a circle.** For closed forms `θ` of degree `n` on `M` and `β` of
degree one on the circle, the period of `pr₁^* θ ∧ pr₂^* β` on the cross product of a class
`y ∈ H_n(M; ℤ)` with the circuit class is the period of `θ` on `y` times the integral of `β` over
the circle. -/
theorem closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass
    (θ : closedForms I M n) (β : closedForms 𝓘(ℝ) (AddCircle p) 1)
    (y : ((singularChains ℤ).obj (TopCat.of M)).homology n) :
    closedFormHomologyPeriod
        ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 θ.property)
          (SmoothForm.mem_closedForms_iff_isClosed.1 β.property)⟩
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of (AddCircle p)) n 1 (n + 1)
          rfl y (fundamentalClass p)) =
      closedFormHomologyPeriod θ y * integralTopForm (AddCircle.orientation p) β.val.val := by
  rw [fundamentalClass_def, closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_loopClass
    (contMDiff_coe_mul p) (zsmulLoop_zero_one_apply p), pathIntegral_coe_mul_eq_integralTopForm]

end AddCircle
