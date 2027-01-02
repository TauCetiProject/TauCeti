/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period.SurfaceGroup.Transgression
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
import TauCeti.Geometry.Manifold.DeRham.AddCircle
import TauCeti.Geometry.Manifold.DeRham.Cover
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct
import TauCeti.Geometry.Manifold.SmoothSingular.Torus
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Integration over a surface is the cup product evaluated on the fundamental chain

Let `M` be a closed connected oriented surface with an isomorphism `e : S⁺(g, 0) ≃* π₁(M, b₀)` from
the closed orientable surface group. Let `V` be a local system on `M`, given by operators `L_γ`,
with an invariant bilinear form `κ`, and let `f`, `f'` be `V`-valued functions on the universal
cover `p : X → M` with `f(γ x) = L_γ f(x) + c(γ)` and `f'(γ x) = L_γ f'(x) + c'(γ)`. If `ζ` is the
two-form on `M` whose pullback is `κ(df ∧ df')`, then

`∫_M ζ = ± (γ, δ) ↦ κ(c(γ), L_γ c'(δ))` evaluated on the fundamental two-chain of the relator,

with a sign `TauCeti.fundamentalChainSign o e` which depends only on the orientation `o` and on `e`
(`TauCeti.integralTopForm_eq_evalFundamentalChain_cup`). So wedge, `κ` and integration are the cup
product, `κ` and evaluation on the fundamental class of the group. More generally, the integral of
any two-form `ζ` with a transgression `T` is, with the same sign, the value of the cochain of `T` on
the fundamental chain (`TauCeti.UniversalCover.Transgression.integralTopForm_eq`).

## The argument

The integral and the value on the fundamental chain are proportional
(`TauCeti.UniversalCover.Transgression.evalFundamentalChain_mul_integralTopForm_comm`), so the
constant has to be computed. For `g = 0` the surface is simply connected and a form with a
transgression is exact. For `g > 0` the constant is tested on products of circle-valued maps.

* A character `P : π₁(M, b₀) → ℤ` is realized by a smooth map `f : M → ℝ / ℤ` with a logarithm `F`
  on the universal cover such that `F(γ x) = F(x) + P(γ)`. For two such maps,
  `∫_M f^* dt ∧ f'^* dt` is the degree of `(f, f') : M → ℝ / ℤ × ℝ / ℤ`, an integer, and the value
  on the fundamental chain is the integer obtained from `(γ, δ) ↦ P(γ) P'(δ)`.
* For the characters dual to `a₁` and `b₁` this value is `1`, so the constant is an integer `c`.
* By Poincaré duality for the integral cup product, there are classes in `H¹(M; ℤ)` whose cup
  product is `±1` on `[M]`. They are pulled back from the angular class of the circle along maps
  `f`, `f'`, so the degree of `(f, f')` is `±1`. It is a multiple of `c`, so `c = ±1`.

## Main definitions

* `TauCeti.fundamentalChainSign`: the sign of the comparison.

## Main results

* `TauCeti.UniversalCover.Transgression.integralTopForm_eq`: integrals of transgressed forms are
  values on the fundamental chain, up to the sign.
* `TauCeti.integralTopForm_eq_evalFundamentalChain_cup`: the formula for products in a local system.
* `TauCeti.fundamentalChainSign_neg`: reversing the orientation changes the sign.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the cup product pairing and the fundamental class of a surface group).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982, Chapter II
  §§3–5 and Chapter V (the fundamental class of a surface group and cup products).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer, 1993,
  Chapter VI (Poincaré duality and cup products).
-/

public section

noncomputable section

open CategoryTheory Function MonoidalCategory Module AlgebraicTopology
open TauCeti.HurewiczOne TauCeti.TopCat TauCeti.UniversalCover
open scoped ContDiff Manifold

-- The cup pairing with unit coefficients is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}

/-! ### Circle-valued maps with prescribed periods -/

section CircleMap

variable [SigmaCompactSpace M] [PathConnectedSpace M]

/-- A smooth map `f` to the circle `ℝ / ℤ` with a logarithm `F` on the universal cover which
changes by the character `P` of the fundamental group: `f ∘ p = F mod ℤ` and
`F (γ x) = F x + P γ`. -/
private structure CircleMap (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (b₀ : M)
    (P : FundamentalGroup M b₀ →* Multiplicative ℤ) where
  toFun : M → AddCircle (1 : ℝ)
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ toFun
  log : C^∞⟮I, UniversalCover b₀; 𝓘(ℝ), ℝ⟯
  log_smul : ∀ γ x, log (γ • x) = log x + ((P γ).toAdd : ℝ)
  coe_log : toFun ∘ proj = fun x ↦ (log x : AddCircle (1 : ℝ))

namespace CircleMap

variable {P Q : FundamentalGroup M b₀ →* Multiplicative ℤ}

omit [I.Boundaryless] in
/-- Every integral character of the fundamental group belongs to a circle map. -/
private theorem nonempty (P : FundamentalGroup M b₀ →* Multiplicative ℤ) :
    Nonempty (CircleMap I b₀ P) := by
  obtain ⟨F, hF, hFP⟩ := UniversalCover.exists_contMDiff_smul_eq_add (I := I) (x₀ := b₀)
    ((Int.castAddHom ℝ).comp (MonoidHom.toAdditiveLeft P))
  have hG : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ (F x : AddCircle (1 : ℝ)) :=
    (AddCircle.contMDiff_coe 1 ∞).comp hF
  obtain ⟨f, ⟨hf, hfp⟩, -⟩ := (UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞)
    b₀).existsUnique_contMDiff_comp_eq UniversalCover.proj_surjective le_rfl hG fun x y hxy ↦ by
      obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hxy
      simp [hFP]
  exact ⟨⟨f, hf, ⟨F, hF⟩, hFP, hfp⟩⟩

/-- The closed one-form `f^* dt`. -/
private def form (f : CircleMap I b₀ P) : closedForms I M 1 :=
  closedForms.mpullback f.toFun f.contMDiff 1
    ⟨AddCircle.timeForm 1,
      SmoothForm.mem_closedForms_iff_isClosed.2 (AddCircle.isClosed_timeForm 1)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [PathConnectedSpace M] in
/-- The form `f^* dt` pulls back to the differential of the logarithm of `f`. -/
private theorem mpullback_proj_form (f : CircleMap I b₀ P) :
    SmoothForm.mpullback proj (contMDiff_proj b₀) f.form.val =
      mextDerivₗ I 0 (SmoothForm.ofFunction f.log) := by
  refine Subtype.ext ?_
  rw [form, closedForms.coe_mpullback, SmoothForm.mpullback_mpullback, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, SmoothForm.coe_mpullback]
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.contMDiff_coe 1 ∞
  have h := congrArg (fun φ ↦ φ.val) (SmoothForm.mpullback_mpullback f.log
    ((↑) : ℝ → AddCircle (1 : ℝ)) f.log.contMDiff hc (AddCircle.timeForm 1))
  simp only [SmoothForm.coe_mpullback, AddCircle.mpullback_coe_timeForm] at h
  rw [f.coe_log]
  refine h.symm.trans ?_
  rw [mpullback_mextDeriv_ofFunction (f.log.contMDiff.mdifferentiable (by simp))
    mdifferentiable_id]
  -- The function `id ∘ F` is `F` by definition.
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [PathConnectedSpace M] in
/-- The periods of `f^* dt` are the values of `-P`. -/
private theorem periodHom_form (f : CircleMap I b₀ P) (γ : FundamentalGroup M b₀) :
    periodHom f.form.val.val b₀ (.ofMul γ) = -((P γ).toAdd : ℝ) := by
  have hc : mextDeriv f.form.val.val = 0 := (mem_closedForms I _).mp f.form.property
  have h := UniversalCover.apply_mk_eq_apply_mk_refl_add_pathClassIntegral
    (f.form.val.isSmoothForm.of_le (by simp)) hc (f.log.contMDiff.of_le (by simp))
    (by simpa using congrArg Subtype.val f.mpullback_proj_form.symm) γ.toPath
  rw [← Path.Homotopic.Quotient.trans_refl γ.toPath, ← UniversalCover.inv_smul_mk, f.log_smul,
    Path.Homotopic.Quotient.trans_refl] at h
  rw [periodHom_apply, toMul_ofMul]
  simp only [map_inv, toAdd_inv, Int.cast_neg] at h
  linarith

end CircleMap

/-- `H¹(M; ℤ)`, with the coefficients in which cup pairings are taken. -/
private abbrev H1Int (M : Type) [TopologicalSpace M] : Type :=
  (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1

/-- The pairing of a class of `H¹(M; ℤ)` with `H₁(M; ℤ)`. -/
private def kronecker {M : Type} [TopologicalSpace M] (u : H1Int M) :
    ((singularChains ℤ).obj (TopCat.of M)).homology 1 →+ ℤ :=
  ((TopCat.of M).singularKronecker ℤ 1 u).hom.toAddMonoidHom

/-- The pullback `f^* θ` of the angular class of the circle. -/
private def CircleMap.angularClass {P : FundamentalGroup M b₀ →* Multiplicative ℤ}
    (f : CircleMap I b₀ P) : H1Int M :=
  TopCat.singularCohomologyMap (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩) 1
    (AddCircle.angularClass 1)

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The value of `f^* θ` on the class of a loop `γ` is `-P γ`. -/
private theorem CircleMap.kronecker_angularClass {P : FundamentalGroup M b₀ →* Multiplicative ℤ}
    (f : CircleMap I b₀ P) (γ : FundamentalGroup M b₀) :
    kronecker f.angularClass (hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ)
      (.ofMul (Group.Abelianization.of γ))) = -(P γ).toAdd := by
  set c := hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ) (.ofMul (Group.Abelianization.of γ))
  have h₁ : kronecker f.angularClass c = kronecker (AddCircle.angularClass 1)
      (ContinuousMap.singularHomologyMap ℤ 1 ⟨f.toFun, f.contMDiff.continuous⟩ c) := by
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
    exact congrArg (fun g ↦ g.hom c) (TopCat.singularKronecker_naturality (k := ℤ)
      (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩) 1 (AddCircle.angularClass 1))
  have h₂ := AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul (p := 1)
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨f.toFun, f.contMDiff.continuous⟩ c)
  rw [homologyPeriodHom_singularHomologyMap (f.contMDiff.of_le (by simp))
    ((AddCircle.timeForm 1).isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1)), mul_one] at h₂
  have h₃ : homologyPeriodHom f.form.val.val c = -((P γ).toAdd : ℝ) := by
    rw [homologyPeriodHom_hurewiczHomologyAddEquiv, f.periodHom_form]
  rw [CircleMap.form, closedForms.coe_mpullback, SmoothForm.coe_mpullback] at h₃
  rw [h₁]
  exact Int.cast_injective (α := ℝ) (h₂.symm.trans (by rw [Int.cast_neg, h₃]))

/-- Every class of `H¹(M; ℤ)` is the pullback of the angular class along a circle map. -/
private theorem exists_circleMap_eq (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (b₀ : M) (u : H1Int M) : ∃ (P : FundamentalGroup M b₀ →* Multiplicative ℤ)
      (f : CircleMap I b₀ P), f.angularClass = u := by
  let P : FundamentalGroup M b₀ →* Multiplicative ℤ := AddMonoidHom.toMultiplicativeRight
    (-(kronecker u).comp ((hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ)).toAddMonoidHom.comp
      (MonoidHom.toAdditive Group.Abelianization.of)))
  obtain ⟨f⟩ := CircleMap.nonempty (I := I) P
  refine ⟨P, f, TopCat.singularCohomology_one_ext _ fun c ↦ ?_⟩
  have h : kronecker f.angularClass = kronecker u :=
    homology_one_addMonoidHom_ext_of_fundamentalGroup (X := .of M) b₀ (.refl ℤ) fun γ ↦ by
      rw [f.kronecker_angularClass]
      simp [P]
  exact DFunLike.congr_fun h c

end CircleMap

/-! ### The integral of a product of circle maps -/

section Degree

variable [CompactSpace M] [PathConnectedSpace M] (o : Manifold.Orientation I M (Fin 2))
  {P Q : FundamentalGroup M b₀ →* Multiplicative ℤ}

/-- The wedge product `f^* dt ∧ f'^* dt`. -/
private def CircleMap.wedge (f : CircleMap I b₀ P) (f' : CircleMap I b₀ Q) : SmoothForm I M ℝ 2 :=
  SmoothForm.wedge f.form.val f'.form.val

/-- The transgression of `f^* dt ∧ f'^* dt` given by the logarithms of `f` and `f'`. -/
private def CircleMap.transgression (f : CircleMap I b₀ P) (f' : CircleMap I b₀ Q) :
    Transgression b₀ (f.wedge f') :=
  .ofEquivariant (κ := ContinuousLinearMap.mul ℝ ℝ) (L := fun _ ↦ .id ℝ ℝ)
    (f := SmoothForm.ofFunction f.log) (f' := SmoothForm.ofFunction f'.log)
    (c := fun γ ↦ ((P γ).toAdd : ℝ)) (c' := fun γ ↦ ((Q γ).toAdd : ℝ)) (fun _ _ _ ↦ rfl)
    (fun γ x ↦ by simpa using f.log_smul γ x) (fun γ x ↦ by simpa using f'.log_smul γ x) (by
      have h := SmoothForm.mpullback_wedge proj (contMDiff_proj b₀) f.form.val f'.form.val
      refine h.trans ?_
      rw [f.mpullback_proj_form, f'.mpullback_proj_form, SmoothForm.wedge_def])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [PathConnectedSpace M] in
/-- The cochain of the transgression of `f^* dt ∧ f'^* dt` is `(γ, δ) ↦ P(γ) Q(δ)`. -/
private theorem CircleMap.cochain_transgression (f : CircleMap I b₀ P) (f' : CircleMap I b₀ Q)
    (x : UniversalCover b₀) (γ δ : FundamentalGroup M b₀) :
    (f.transgression f').cochain x γ δ = (((P γ).toAdd * (Q δ).toAdd : ℤ) : ℝ) := by
  refine (Transgression.cochain_ofEquivariant _ (fun _ _ _ ↦ rfl) _ _ _ x γ δ).trans ?_
  simp

/-- The map `(f, f')` to the torus. -/
private def CircleMap.prod (f : CircleMap I b₀ P) (f' : CircleMap I b₀ Q) :
    C(M, AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  ⟨fun x ↦ (f.toFun x, f'.toFun x), (f.contMDiff.prodMk f'.contMDiff).continuous⟩

/-- The integral fundamental class of the surface, on the presentation of `H₂(M; ℤ)` in which
periods are stated. -/
private def surfaceClass [ChartedSpace E M] (hE : finrank ℝ E = 1 + 1) :
    ((singularChains ℤ).obj (TopCat.of M)).homology 2 :=
  (o.toHomologicalOrientation hE).intFundamentalClass hE

omit [PathConnectedSpace M] in
/-- The integral of `f^* dt ∧ f'^* dt` is the degree of `(f, f')` as a map to the torus. -/
private theorem CircleMap.exists_integralTopForm_wedge [ChartedSpace E M]
    (hE : finrank ℝ E = 1 + 1) (f : CircleMap I b₀ P) (f' : CircleMap I b₀ Q) :
    ∃ n : ℤ, integralTopForm o (f.wedge f').val = n ∧
      ContinuousMap.singularHomologyMap ℤ 2 (f.prod f') (surfaceClass o hE) =
        n • addCircleProdFundamentalClass 1 1 := by
  -- The model of a product of manifolds is `ModelProd ℝ ℝ`, which is `ℝ × ℝ` by definition.
  let _ : ChartedSpace (ℝ × ℝ) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) _)
  have hk := f.contMDiff.prodMk f'.contMDiff
  obtain ⟨n, hn, -⟩ := (isFundamentalClass_addCircleProdFundamentalClass 1 1).existsUnique_eq_smul
    (E := ℝ × ℝ) (by simp)
    (ContinuousMap.singularHomologyMap ℤ 2 (f.prod f') (surfaceClass o hE))
  have hn' := hn.trans (int_smul_eq_zsmul _ n _)
  refine ⟨n, ?_, hn'⟩
  have hw : f.wedge f' = (closedForms.mpullback _ hk 2 (AddCircle.wedgeTimeForm 1 1)).val := by
    rw [closedForms.coe_mpullback, AddCircle.coe_wedgeTimeForm]
    have hm := SmoothForm.mpullback_wedge _ hk
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm 1))
    refine Eq.trans ?_ hm.symm
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, CircleMap.wedge,
      CircleMap.form, CircleMap.form, closedForms.coe_mpullback, closedForms.coe_mpullback]
    rfl
  have h := closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass hE o hk
    (AddCircle.wedgeTimeForm 1 1)
  have h' := congrArg (closedFormHomologyPeriod (AddCircle.wedgeTimeForm 1 1)) hn'
  have h'' := map_zsmul (closedFormHomologyPeriod (AddCircle.wedgeTimeForm 1 1)) n
    (addCircleProdFundamentalClass 1 1)
  rw [AddCircle.closedFormHomologyPeriod_wedgeTimeForm_addCircleProdFundamentalClass] at h''
  rw [hw, closedForms.coe_mpullback, SmoothForm.coe_mpullback]
  exact h.symm.trans (h'.trans (h''.trans (by simp)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [PathConnectedSpace M] in
/-- If `(f, f')_* z = n [T]` on the torus `T`, then `f^* θ ⌣ f'^* θ` takes on `z` a multiple of `n`
as its value. -/
private theorem CircleMap.dvd_singularCupPairing_angularClass (f : CircleMap I b₀ P)
    (f' : CircleMap I b₀ Q) {n : ℤ} {z : ((singularChains ℤ).obj (TopCat.of M)).homology 2}
    (hz : ContinuousMap.singularHomologyMap ℤ 2 (f.prod f') z =
      n • addCircleProdFundamentalClass 1 1) :
    n ∣ (TopCat.of M).singularCupPairing ℤ (p := 1) (q := 1) (n := 2) rfl z f.angularClass
      f'.angularClass := by
  let u : H1Int (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := TopCat.singularCohomologyMap
    (TopCat.ofHom ContinuousMap.fst) 1 (AddCircle.angularClass 1)
  let v : H1Int (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := TopCat.singularCohomologyMap
    (TopCat.ofHom ContinuousMap.snd) 1 (AddCircle.angularClass 1)
  have hu : f.angularClass = TopCat.singularCohomologyMap (TopCat.ofHom (f.prod f')) 1 u := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rfl
  have hv : f'.angularClass = TopCat.singularCohomologyMap (TopCat.ofHom (f.prod f')) 1 v := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rfl
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hz
  rw [hu, hv]
  -- Evaluation of a class of degree two, as a linear map on the homology of the torus.
  let φ := ((TopCat.of (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).singularKronecker ℤ 2
    ((TopCat.of _).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
      1 1 2 rfl u v)).hom
  exact ⟨φ (addCircleProdFundamentalClass 1 1),
    (TopCat.singularCupPairing_naturality ℤ (TopCat.ofHom (f.prod f')) (p := 1) (q := 1) (n := 2)
      rfl z u v).trans ((TopCat.singularCupPairing_apply ..).trans
        ((congrArg φ hz).trans ((map_zsmul φ n _).trans (smul_eq_mul _ _))))⟩

/-- By Poincaré duality, some pair of circle maps has degree `±1`, as soon as some character takes
the value one. -/
private theorem exists_circleMap_isUnit_integralTopForm
    (P₀ : FundamentalGroup M b₀ →* Multiplicative ℤ) (γ₀ : FundamentalGroup M b₀)
    (hP₀ : (P₀ γ₀).toAdd = 1) :
    ∃ (P Q : FundamentalGroup M b₀ →* Multiplicative ℤ) (f : CircleMap I b₀ P)
      (f' : CircleMap I b₀ Q) (n : ℤ), IsUnit n ∧ integralTopForm o (f.wedge f').val = n := by
  let _ : ChartedSpace E M := I.toHomeomorph.chartedSpaceComp M
  have hE : finrank ℝ E = 1 + 1 := by simpa using o.card_eq.symm
  obtain ⟨f'⟩ := CircleMap.nonempty (I := I) P₀
  obtain ⟨u, hu⟩ := (o.toHomologicalOrientation
    hE).exists_forall_singularCupPairing_eq_singularKronecker hE (p := 1) (q := 1) rfl
      (hurewiczHomologyAddEquiv (X := .of M) b₀ (.refl ℤ) (.ofMul (Group.Abelianization.of γ₀)))
  obtain ⟨P, f, rfl⟩ := exists_circleMap_eq I b₀ u
  obtain ⟨n, hn, hk⟩ := f.exists_integralTopForm_wedge o hE f'
  refine ⟨P, P₀, f, f', n, ?_, hn⟩
  have h := (hu f'.angularClass).trans (f'.kronecker_angularClass γ₀)
  rw [hP₀] at h
  exact isUnit_of_dvd_unit (h ▸ f.dvd_singularCupPairing_angularClass f' hk) isUnit_one.neg

end Degree

/-! ### The integral is the value on the fundamental chain, up to a sign -/

section Sign

variable [CompactSpace M] {ζ : SmoothForm I M ℝ 2} {g : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- On a simply connected manifold, a two-form with a transgression is exact. -/
private theorem mem_exactForms_of_subsingleton [PathConnectedSpace M]
    [Subsingleton (FundamentalGroup M b₀)]
    (T : Transgression b₀ ζ) : ζ ∈ exactForms I M 2 := by
  -- The projection of the universal cover is a diffeomorphism.
  have hinj : Injective (proj : UniversalCover b₀ → M) := fun x y hxy ↦ by
    obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hxy
    simp [Subsingleton.elim γ 1]
  let Φ := (UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞) b₀).diffeomorphOfBijective
    ⟨hinj, UniversalCover.proj_surjective⟩
  have hΦp : ⇑Φ = proj := IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦ : proj ∘ Φ.symm = id := hΦp ▸ funext Φ.apply_symm_apply
  rw [exactForms_succ]
  refine ⟨SmoothForm.mpullback Φ.symm Φ.symm.contMDiff T.primitive, ?_⟩
  rw [SmoothForm.mextDerivₗ_mpullback, T.mextDerivₗ_primitive, SmoothForm.mpullback_mpullback]
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, hΦ, mpullback_id]

variable [ConnectedSpace M] (o : Manifold.Orientation I M (Fin 2))
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀)

omit [I.Boundaryless] in
/-- The circle maps dual to the first handle: the value of their transgression on the fundamental
chain is one. -/
private theorem exists_transgression_eval_eq_one (hg : 0 < g) :
    ∃ (P Q : FundamentalGroup M b₀ →* Multiplicative ℤ) (f : CircleMap I b₀ P)
      (f' : CircleMap I b₀ Q) (γ₀ : FundamentalGroup M b₀), (P γ₀).toAdd = 1 ∧
      ∀ x, SurfaceGroup.Orientable.evalFundamentalChain
        (fun γ δ ↦ (f.transgression f').cochain x (e γ) (e δ)) = 1 := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let j : Fin g := ⟨0, hg⟩
  let α : Fin g → Multiplicative ℤ := fun i ↦ .ofAdd (if i = j then 1 else 0)
  let PA : SurfaceGroup.Orientable g 0 →* Multiplicative ℤ :=
    SurfaceGroup.Orientable.lift α 1 1 (by
      rw [SurfaceGroup.orientableWord_of_commute fun _ ↦ .all _ _]; simp)
  let PB : SurfaceGroup.Orientable g 0 →* Multiplicative ℤ :=
    SurfaceGroup.Orientable.lift 1 α 1 (by
      rw [SurfaceGroup.orientableWord_of_commute fun _ ↦ .all _ _]; simp)
  obtain ⟨f⟩ := CircleMap.nonempty (I := I) (PA.comp e.symm.toMonoidHom)
  obtain ⟨f'⟩ := CircleMap.nonempty (I := I) (PB.comp e.symm.toMonoidHom)
  refine ⟨_, _, f, f', e (.a g 0 j), by simp [PA, α], fun x ↦ ?_⟩
  have h := SurfaceGroup.Orientable.evalFundamentalChain_mul_eq_one (R := ℤ) j (P := PA) (Q := PB)
    (by simp [PA, α]) (by simp [PB]) (by simp [PB, α])
  have h' := congrArg (Int.castAddHom ℝ) h
  rw [SurfaceGroup.Orientable.map_evalFundamentalChain] at h'
  refine Eq.trans (congrArg _ (funext₂ fun γ δ ↦ ?_)) (h'.trans (by simp))
  rw [CircleMap.cochain_transgression]
  simp

/-- The integrals of transgressed forms are the values on the fundamental chain, up to one sign. -/
private theorem exists_units_integralTopForm_eq :
    ∃ ε : ℤˣ, ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
      integralTopForm o ζ.val = ((ε : ℤ) : ℝ) *
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (FundamentalGroup M b₀) := e.symm.injective.subsingleton
    refine ⟨1, fun ζ T x ↦ ?_⟩
    rw [(mem_exactForms_iff_integralTopForm_eq_zero o).1 (mem_exactForms_of_subsingleton T),
      SurfaceGroup.Orientable.evalFundamentalChain_eq_zero_of_genus_zero, mul_zero]
  obtain ⟨P, Q, f, f', γ₀, hγ₀, hf⟩ := exists_transgression_eval_eq_one (I := I) e hg
  obtain ⟨P', Q', k, k', n, hn, hk⟩ := exists_circleMap_isUnit_integralTopForm o P γ₀ hγ₀
  let _ : ChartedSpace E M := I.toHomeomorph.chartedSpaceComp M
  obtain ⟨c, hc, -⟩ := f.exists_integralTopForm_wedge o (by simpa using o.card_eq.symm) f'
  -- The constant of proportionality is the integer `c`, by the normalized pair `f`, `f'`.
  have key (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀) :
      integralTopForm o ζ.val = (c : ℝ) *
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
    have h := (f.transgression f').evalFundamentalChain_mul_integralTopForm_comm o e T x
    rw [hf, hc, one_mul] at h
    rw [h, mul_comm]
  -- It is a unit, because the unit `n` is a multiple of it.
  have hcu : IsUnit c := by
    obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
    have h := key _ (k.transgression k') x
    simp only [CircleMap.cochain_transgression] at h
    have h' := SurfaceGroup.Orientable.map_evalFundamentalChain (Int.castAddHom ℝ)
      fun γ δ ↦ (P' (e γ)).toAdd * (Q' (e δ)).toAdd
    simp only [Int.coe_castAddHom] at h'
    rw [hk, ← h', ← Int.cast_mul, Int.cast_inj] at h
    exact isUnit_of_mul_isUnit_left (h ▸ hn)
  exact ⟨hcu.unit, key⟩

open Classical in
/-- **The sign of an identification of `π₁(M)` with a surface group.** For a closed connected
oriented surface `M` and an isomorphism `e : S⁺(g, 0) ≃* π₁(M, b₀)`, this is `1` if integrals over
`M` are the values of transgressions on the fundamental chain of the relator, and `-1` otherwise. In
the second case they are minus these values
(`TauCeti.UniversalCover.Transgression.integralTopForm_eq`). For `g = 0` both sides vanish, and the
sign is `1`. -/
def fundamentalChainSign : ℤˣ :=
  if ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
    integralTopForm o ζ.val =
      SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) then 1 else -1

/-- **Integration is evaluation on the fundamental chain.** Let `M` be a closed connected oriented
surface whose fundamental group is identified with `S⁺(g, 0)`. The integral of a two-form `ζ` with a
transgression `T` is, up to the sign `fundamentalChainSign o e`, the value of the cochain of `T` on
the fundamental chain of the relator. The sign does not depend on `ζ` or `T`. -/
theorem UniversalCover.Transgression.integralTopForm_eq (T : Transgression b₀ ζ)
    (x : UniversalCover b₀) :
    integralTopForm o ζ.val = ((fundamentalChainSign o e : ℤ) : ℝ) *
      SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) := by
  rw [fundamentalChainSign]
  split_ifs with h
  · simpa using h ζ T x
  obtain ⟨ε, hε⟩ := exists_units_integralTopForm_eq o e
  obtain rfl : ε = -1 := (Int.units_eq_one_or ε).resolve_left fun h₁ ↦
    h fun ζ T x ↦ by simpa [h₁] using hε ζ T x
  exact hε ζ T x

/-- The sign is `1` exactly when integrals of transgressed forms are the values on the fundamental
chain. -/
theorem fundamentalChainSign_eq_one_iff : fundamentalChainSign o e = 1 ↔
    ∀ (ζ : SmoothForm I M ℝ 2) (T : Transgression b₀ ζ) (x : UniversalCover b₀),
      integralTopForm o ζ.val =
        SurfaceGroup.Orientable.evalFundamentalChain fun γ δ ↦ T.cochain x (e γ) (e δ) :=
  ⟨fun h ζ T x ↦ by simpa [h] using T.integralTopForm_eq o e x, fun h ↦ ite_eq_left h⟩

/-- Reversing the orientation of a surface of positive genus changes the sign. -/
theorem fundamentalChainSign_neg (hg : 0 < g) :
    fundamentalChainSign (-o) e = -fundamentalChainSign o e := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨P, Q, f, f', -, -, hf⟩ := exists_transgression_eval_eq_one (I := I) e hg
  obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
  have h := (f.transgression f').integralTopForm_eq o e x
  have h' := (f.transgression f').integralTopForm_eq (-o) e x
  rw [integralTopForm_neg, h, hf, mul_one, mul_one] at h'
  exact Units.ext (Int.cast_injective (α := ℝ) (by simpa using h'.symm))

section LocalSystem

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : V →L[ℝ] V →L[ℝ] ℝ}
  {L : FundamentalGroup M b₀ → V →L[ℝ] V} {f f' : SmoothForm I (UniversalCover b₀) V 0}
  {c c' : FundamentalGroup M b₀ → V}

/-- **Wedge and integration are cup product and evaluation in a local system.** Let `M` be a closed
connected oriented surface with `e : S⁺(g, 0) ≃* π₁(M, b₀)`, and `L` an action of `π₁(M, b₀)` on `V`
preserving the bilinear form `κ`. Let `f`, `f'` be functions on the universal cover with
`f(γ x) = L_γ f(x) + c(γ)` and `f'(γ x) = L_γ f'(x) + c'(γ)`, and `ζ` the two-form on `M` which
pulls back to `κ(df ∧ df')`. Then `∫_M ζ` is, up to the sign `fundamentalChainSign o e`, the value
of the cup product `κ(c(γ), L_γ c'(δ))` on the fundamental chain. -/
theorem integralTopForm_eq_evalFundamentalChain_cup (hL : ∀ γ v w, κ (L γ v) (L γ w) = κ v w)
    (hLm : ∀ γ δ v, L (γ * δ) v = L γ (L δ v))
    (hf : ∀ γ x, f.val (γ • x) 0 = L γ (f.val x 0) + c γ)
    (hf' : ∀ γ x, f'.val (γ • x) 0 = L γ (f'.val x 0) + c' γ)
    (hζ : SmoothForm.mpullback proj (contMDiff_proj b₀) ζ =
      SmoothForm.wedgeWith κ (mextDerivₗ I 0 f) (mextDerivₗ I 0 f')) :
    integralTopForm o ζ.val = ((fundamentalChainSign o e : ℤ) : ℝ) *
      SurfaceGroup.Orientable.evalFundamentalChain
        fun γ δ ↦ κ (c (e γ)) (L (e γ) (c' (e δ))) := by
  obtain ⟨x⟩ : Nonempty (UniversalCover b₀) := inferInstance
  simpa only [Transgression.cochain_ofEquivariant hL hLm hf hf' hζ] using
    (Transgression.ofEquivariant hL hf hf' hζ).integralTopForm_eq o e x

end LocalSystem

end Sign

end TauCeti
