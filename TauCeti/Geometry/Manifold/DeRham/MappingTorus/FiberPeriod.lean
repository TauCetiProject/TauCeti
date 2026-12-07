/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Manifold.SmoothSingular.Torus

/-!
# The fiber period of a mapping torus and the area transgression of seamed paths

Let `φ` be a diffeomorphism of a manifold `M` preserving a closed two-form `σ`, and let
`Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` be its smooth mapping torus. The fiber form `σ_v`
(`TauCeti.SmoothMappingTorus.fiberForm`) is the closed two-form on `Y_φ` whose pullback to
`ℝ × M` is `σ` on the second factor. Its periods on integral singular homology form the **fiber
period homomorphism** `H₂(Y_φ; ℤ) → ℝ` (`TauCeti.SmoothMappingTorus.fiberPeriodHom`).

A smooth map `u : ℝ × ℝ → M` with `u (s, t + 1) = φ⁻¹ (u (s, t))` is a family `s ↦ u (s, ·)` of
smooth sections `t ↦ [t, u (s, t)]` of the projection `Y_φ → ℝ / ℤ`; when it is also `1`-periodic
in `s` it is a loop of sections, which sweeps out the torus `(t, s) ↦ [t, u (s, t)]`. The period of
`σ_v` on the class of this torus, with the orientation `dt ∧ ds` of the parameter torus, is its
area

`∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds = -∫_u σ`

(`TauCeti.SmoothMappingTorus.fiberPeriodHom_singularHomologyMap_addCircleProdFundamentalClass`),
where `∫_u σ = ∫₀¹ ∫₀¹ σ(∂_s u, ∂_t u) dt ds` is the integral of `σ` over `u` in the orientation
`ds ∧ dt` of `TauCeti.rectangleIntegral`, the one in which the action functional of seamed paths
measures seamed cylinders (`TauCeti.cylinderAction`). Read on the real coordinates of the parameter
torus, the torus is the quotient map `ℝ × M → Y_φ` after `(t, s) ↦ (t, u (s, t))`, which pulls
`σ_v` back to `σ(∂_t u, ∂_s u)`; the period of a closed two-form on the image of the class of the
torus is the integral of its pullback over a fundamental square
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`).

The topological counterpart of these loops are the loops of seamed paths. A `φ⁻¹`-seamed path is a
path `γ` with `γ 1 = φ⁻¹ (γ 0)` (`TauCeti.SeamedPath`), that is a section of the topological
mapping torus of `φ⁻¹`, which is homeomorphic to `Y_φ`
(`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), and a loop of seamed paths has a torus
class (`TauCeti.SeamedPath.torusClassHom`). The **area transgression**
`TauCeti.SmoothMappingTorus.areaTransgression` is the fiber period homomorphism read on the second
homology of the topological mapping torus. On the torus class of a loop of seamed paths traced by a
smooth map `u` as above it is the area `-∫_u σ` of the swept torus
(`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom`), and it vanishes on loops of
constant paths, whose tori lie over circles of `M`
(`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom_eq_zero_of_const`).

The same area is the integral `∫_v σ`, in the orientation `ds ∧ dt`, of the reflected map
`v (s, t) = u (-s, t)`
(`areaTransgression_torusClassHom_eq_rectangleIntegral_comp_prodMap_neg_id`, in the namespace
`TauCeti.SmoothMappingTorus`): the densities satisfy `σ(∂_s v, ∂_t v) = σ(∂_t u, ∂_s u)` at the
reflected point (`TauCeti.mpullback_comp_prodMap_neg_id_apply_eq_mpullback_apply_swap`). So the
torus swept by a loop of sections, read in the order `(t, s)` with the orientation `dt ∧ ds`, and
the reflected family, read in the order `(s, t)` with the orientation `ds ∧ dt`, have the same
area: the two readings of Floer–Novikov theory, related by the reflection `s ↦ -s`, assign the same
area transgression to a loop of sections.

For a symplectomorphism `φ` and its symplectic form `σ`, this is the area transgression of the
Floer theory of `φ⁻¹`: with the Chern transgression it defines the period homomorphism of loops of
seamed paths and the reference-cylinder cover (`TauCeti.Floer.seamedPeriodHom`,
`TauCeti.Floer.ReferenceCylinderCover`). It need not vanish when `σ` vanishes on spheres: for the
identity of the torus `ℝ² / ℤ²` with its area form, the loop of paths `t ↦ ([t], [s])` has area
transgression `1`.

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberPeriodHom hσ hσc`: the periods `H₂(Y_φ; ℤ) → ℝ` of the fiber
  form of a closed `φ`-invariant two-form.
* `TauCeti.SmoothMappingTorus.areaTransgression hσ hσc`: the same periods on the second homology
  of the topological mapping torus of `φ⁻¹`, in which loops of `φ⁻¹`-seamed paths sweep out their
  torus classes.

## Main results

* `TauCeti.SmoothMappingTorus.fiberPeriodHom_singularHomologyMap_addCircleProdFundamentalClass`:
  the fiber period of the torus swept out by a smooth loop of sections is its area.
* `TauCeti.SmoothMappingTorus.areaTransgression_singularHomologyMap_sectionFamily`,
  `TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom`: the area transgression of the torus
  swept out by a smooth loop of seamed paths is its area.
* `TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom_eq_zero_of_const`: a loop of
  constant seamed paths has area transgression zero.
* `areaTransgression_torusClassHom_eq_rectangleIntegral_comp_prodMap_neg_id`, in the namespace
  `TauCeti.SmoothMappingTorus`: the area transgression is also the area of the reflected family in
  the orientation `ds ∧ dt`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the period characters of loops of sections of
  the mapping torus, computed from the swept integral.
-/

public section

noncomputable section

open Set MeasureTheory Function CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

variable (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)

/-- **The fiber period homomorphism** `H₂(Y_φ; ℤ) → ℝ` of a closed two-form `σ` preserved by `φ`:
the period `⟨[σ_v], ·⟩` of the closed fiber form `σ_v` (`TauCeti.SmoothMappingTorus.fiberForm`) on
integral singular homology. -/
def fiberPeriodHom :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2 →+ ℝ :=
  closedFormHomologyPeriod ⟨fiberForm φ σ hσ, (isClosed_fiberForm_iff.2 hσc).mem_closedForms⟩

/-- The fiber period homomorphism is the period homomorphism of the fiber form. -/
theorem fiberPeriodHom_apply
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2) :
    fiberPeriodHom hσ hσc c = closedFormHomologyPeriod
      ⟨fiberForm φ σ hσ, (isClosed_fiberForm_iff.2 hσc).mem_closedForms⟩ c :=
  (rfl)

variable {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- The map `(t, s) ↦ (t, u(s, t))` of the plane into `ℝ × M` is smooth when `u` is. -/
private theorem contMDiff_fst_prodMk_comp_swap (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) ∞ fun z : ℝ × ℝ ↦ (z.1, u (z.2, z.1)) :=
  contDiff_fst.contMDiff.prodMk (hu.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- A map of the torus that reads `(t, s) ↦ [t, u(s, t)]` on the real coordinates is
`(t, s) ↦ (t, u(s, t))` followed by the quotient map `ℝ × M → Y_φ`. -/
private theorem comp_prodMap_coe_eq {G : UnitAddCircle × UnitAddCircle → SmoothMappingTorus φ}
    (hG : ∀ t s : ℝ, G (t, s) = mk φ t (u (s, t))) :
    G ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      uncurry (mk φ) ∘ fun z : ℝ × ℝ ↦ (z.1, u (z.2, z.1)) :=
  funext fun z ↦ hG z.1 z.2

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- A map of the torus into the mapping torus that reads `(t, s) ↦ [t, u(s, t)]` on the real
coordinates is smooth when `u` is. -/
private theorem contMDiff_of_apply_coe_coe (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    {G : UnitAddCircle × UnitAddCircle → SmoothMappingTorus φ}
    (hG : ∀ t s : ℝ, G (t, s) = mk φ t (u (s, t))) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞ G := by
  rw [← (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff_comp_iff
    (QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective) le_rfl,
    comp_prodMap_coe_eq hG]
  exact (contMDiff_uncurry_mk φ).comp (contMDiff_fst_prodMk_comp_swap hu)

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- On the real coordinates of the torus, a map `(t, s) ↦ [t, u(s, t)]` pulls the fiber form back
to `σ(∂_t u, ∂_s u)`, which is `-σ(∂_s u, ∂_t u)`. -/
private theorem mpullback_fiberForm_apply_coe_coe (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    {G : UnitAddCircle × UnitAddCircle → SmoothMappingTorus φ}
    (hG : ∀ t s : ℝ, G (t, s) = mk φ t (u (s, t))) (z : ℝ × ℝ) :
    (SmoothForm.mpullback G (contMDiff_of_apply_coe_coe hu hG) (fiberForm φ σ hσ)).val
        ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      -TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u σ.val (z.2, z.1) ![(1, 0), (0, 1)] := by
  have hGs := contMDiff_of_apply_coe_coe hu hG
  have hq : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) :=
    (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff.mdifferentiable (by simp)
  have hh := contMDiff_fst_prodMk_comp_swap hu
  -- Read the pullback along `G` at `[z]` as the pullback along `G ∘ q` at `z`, where the quotient
  -- map `q : ℝ × ℝ → UnitAddCircle × UnitAddCircle` has derivative the identity.
  have h₁ : (SmoothForm.mpullback G hGs (fiberForm φ σ hσ)).val
      ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
        (G ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle))
        (fiberForm φ σ hσ).val z ![(1, 0), (0, 1)] := by
    rw [TauCeti.mpullback_comp hq (hGs.mdifferentiable (by simp)), TauCeti.mpullback_apply,
      AddCircle.mfderiv_prodMap_coe, SmoothForm.coe_mpullback]
    -- The identity derivative leaves the standard frame unchanged.
    rfl
  -- On `ℝ × ℝ` the fiber form pulls back along `uncurry mk` to `σ` on the second factor.
  have hmk : TauCeti.mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (fiberForm φ σ hσ).val =
      TauCeti.mpullback (𝓘(ℝ).prod I) I Prod.snd σ.val := by
    rw [← SmoothForm.coe_mpullback _ (contMDiff_uncurry_mk φ), mpullback_uncurry_mk_fiberForm,
      SmoothForm.coe_mpullback]
  rw [h₁, comp_prodMap_coe_eq hG, TauCeti.mpullback_comp (hh.mdifferentiable (by simp))
      ((contMDiff_uncurry_mk φ).mdifferentiable (by simp)), hmk,
    ← TauCeti.mpullback_comp (hh.mdifferentiable (by simp)) mdifferentiable_snd]
  have hsnd : Prod.snd ∘ (fun z : ℝ × ℝ ↦ (z.1, u (z.2, z.1))) = u ∘ Prod.swap :=
    rfl
  rw [hsnd]
  exact TauCeti.mpullback_comp_prod_swap_apply (hu.mdifferentiableAt (by simp)) σ.val

/-- **The fiber period of a swept torus is its area.** Let `u : ℝ × ℝ → M` be smooth and let
`G : (ℝ / ℤ)² → Y_φ` be the torus that reads `(t, s) ↦ [t, u(s, t)]` on the real coordinates, so
that `s ↦ u(s, ·)` is a loop of sections of the mapping torus. Then the period of the fiber form
`σ_v` on the class `G_*[T]` of the torus, oriented by `dt ∧ ds`, is
`∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds`, which is minus the integral of `σ` over `u` in the orientation
`ds ∧ dt` of `TauCeti.rectangleIntegral`. -/
theorem fiberPeriodHom_singularHomologyMap_addCircleProdFundamentalClass
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (G : C(UnitAddCircle × UnitAddCircle, SmoothMappingTorus φ))
    (hG : ∀ t s : ℝ, G (t, s) = mk φ t (u (s, t))) :
    fiberPeriodHom hσ hσc
        (ContinuousMap.singularHomologyMap ℤ 2 G (addCircleProdFundamentalClass 1 1)) =
      -rectangleIntegral σ.val u (0, 0) (1, 1) := by
  have hGs := contMDiff_of_apply_coe_coe hu hG
  -- The integrand of the integral of `σ` over `u`.
  let f : ℝ × ℝ → ℝ := fun z ↦ TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I u σ.val z ![(1, 0), (0, 1)]
  have hf (z : ℝ × ℝ) : f z = σ.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] :=
    mpullback_apply_pair _ _ _ _ _
  -- The period lemma is stated for the continuous map built from the smooth map `G`.
  have hGc : (⟨G, hGs.continuous⟩ : C(_, _)) = G := ContinuousMap.ext fun _ ↦ rfl
  -- The period is the integral of the pullback over the torus, read on a fundamental square.
  rw [fiberPeriodHom_apply, ← hGc,
    closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass hGs,
    AddCircle.integralTopForm_prod_eq_setIntegral 1 1
      ((SmoothForm.isSmoothForm _).integrableTopForm
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
        (Module.Basis.finTwoProd ℝ)) 0 0, zero_add]
  calc _ = ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, -f z.swap :=
        setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun z _ ↦
          mpullback_fiberForm_apply_coe_coe hσ hu hG z
    _ = -∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f z := by
        rw [integral_neg, Measure.volume_eq_prod, setIntegral_prod_swap]
    _ = -∫ z in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), f z := by
        rw [← Icc_prod_Icc]
        congr 1
        refine setIntegral_congr_set ?_
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
    _ = _ := by
        rw [← (σ.isSmoothForm.of_le (by simp)).setIntegral_eq_rectangleIntegral
          (hu.of_le (by simp)) (by simp)]
        simp only [hf]

/-! ### The area transgression of loops of seamed paths -/

/-- **The area transgression of loops of seamed paths**: the fiber period homomorphism of a closed
two-form `σ` preserved by `φ`, read on the topological mapping torus of `φ⁻¹` through
`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. That mapping torus is the one in which the
loops of `φ⁻¹`-seamed paths, the paths `γ` with `γ 1 = φ⁻¹ (γ 0)`, sweep out their torus classes
(`TauCeti.SeamedPath.torusClassHom`), and on these classes it is the area of the swept torus
(`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom`). For `φ` a symplectomorphism and
`σ` its symplectic form, it is the area transgression `Iω` of the reference-cylinder cover
(`TauCeti.Floer.seamedPeriodHom`). -/
def areaTransgression :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ :=
  (fiberPeriodHom hσ hσc).comp
    (ContinuousMap.singularHomologyMap ℤ 2
      (homeomorphMappingTorus φ).symm.toContinuousMap).toAddMonoidHom

/-- The area transgression is the fiber period of the image in the smooth mapping torus. -/
theorem areaTransgression_apply
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm))) :
    areaTransgression hσ hσc c =
      fiberPeriodHom hσ hσc (ContinuousMap.singularHomologyMap ℤ 2
        (homeomorphMappingTorus φ).symm.toContinuousMap c) :=
  (rfl)

/-- **The area transgression of a smooth family of seamed paths is the area it sweeps out.** Let
`u : ℝ × ℝ → M` be smooth with `u (s, t + 1) = φ⁻¹ (u (s, t))`, and let `ℓ` be a circle of
`φ⁻¹`-seamed paths with `ℓ [s] = u (s, ·)` on `[0, 1]`. Then the area transgression of the torus
`(t, s) ↦ MappingTorus.mk _ (u (s, t)) t` swept out by `ℓ` in the topological mapping torus is
`∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds = -∫_u σ`. -/
theorem areaTransgression_singularHomologyMap_sectionFamily (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t)))
    (ℓ : C(UnitAddCircle, SeamedPath φ.toHomeomorph.symm))
    (hℓ : ∀ (s : ℝ) (t : unitInterval), (ℓ s).val t = u (s, t)) :
    areaTransgression hσ hσc (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ ℓ).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) =
      -rectangleIntegral σ.val u (0, 0) (1, 1) := by
  refine (areaTransgression_apply hσ hσc _).trans ?_
  rw [← ContinuousMap.singularHomologyMap_comp]
  refine fiberPeriodHom_singularHomologyMap_addCircleProdFundamentalClass hσ hσc hu _
    fun t s ↦ ?_
  -- Both sides are `1`-periodic in `t`, so they agree at `t` as soon as they agree at the
  -- fractional part of `t`, where they do by the definition of the section of a seamed path.
  have hA : Periodic (fun t : ℝ ↦ (homeomorphMappingTorus φ).symm
      (SeamedPath.sectionFamily _ ℓ ((s : UnitAddCircle), (t : UnitAddCircle)))) 1 :=
    fun t ↦ by simp
  have hB : Periodic (fun t ↦ mk φ t (u (s, t))) 1 :=
    fun t ↦ by simp only [hseam, mk_add_one, Diffeomorph.apply_symm_apply]
  have h := SeamedPath.sectionHomeomorph_apply _ (ℓ s)
    ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine (hA.apply_fract t).symm.trans (Eq.trans ?_ (hB.apply_fract t))
  simp only [SeamedPath.sectionFamily_apply, h, hℓ, homeomorphMappingTorus_symm_mk]

/-- **The area transgression of the torus class of a loop of seamed paths is the area it sweeps
out.** Let `p` be a loop of `φ⁻¹`-seamed paths at `γ` traced by a smooth map `u : ℝ × ℝ → M`, so
that `p s = u (s, ·)` on `[0, 1]`, with `u` periodic in `s` and `u (s, t + 1) = φ⁻¹ (u (s, t))`.
Then the area transgression of its torus class is `∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds = -∫_u σ`. -/
theorem areaTransgression_torusClassHom (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t))) (hper : ∀ s t, u (s + 1, t) = u (s, t))
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (s, t)) :
    areaTransgression hσ hσc (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      -rectangleIntegral σ.val u (0, 0) (1, 1) := by
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  rw [SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap _ p ℓ hℓ]
  refine areaTransgression_singularHomologyMap_sectionFamily hσ hσc hu hseam ℓ fun s t ↦ ?_
  -- Both sides are `1`-periodic in `s`, so they agree at `s` as soon as they agree at the
  -- fractional part of `s`, where `ℓ` traces `p`.
  have hA : Periodic (fun s : ℝ ↦ (ℓ s).val t) 1 := fun s ↦ by simp
  have hB : Periodic (fun s ↦ u (s, t)) 1 := fun s ↦ hper s t
  refine (hA.apply_fract s).symm.trans (Eq.trans ?_ (hB.apply_fract s))
  have h := hℓ ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  simp only at h ⊢
  rw [h, hp]

/-- **A loop of constant seamed paths has zero area transgression.** If each path of a loop `p` of
`φ⁻¹`-seamed paths is constant, at a smooth `1`-periodic family `x s` (whose points are then
fixed by `φ`, by the seam condition), the torus it sweeps out lies over a circle of `M`, and its
area transgression vanishes. -/
theorem areaTransgression_torusClassHom_eq_zero_of_const {x : ℝ → M}
    (hx : ContMDiff 𝓘(ℝ) I ∞ x) (hper : ∀ s, x (s + 1) = x s)
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = x s) :
    areaTransgression hσ hσc (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) = 0 := by
  -- The seam condition of the constant path `p (fun _ ↦ s)` makes `x s` a fixed point of `φ⁻¹`
  -- for `s ∈ [0, 1]`, and periodicity extends this to all `s`.
  have hfix (s : ℝ) : φ.symm (x s) = x s := by
    have h := (p fun _ ↦ ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩).property
    rw [hp, hp, Periodic.apply_fract hper] at h
    exact h.symm
  rw [areaTransgression_torusClassHom hσ hσc (u := x ∘ Prod.fst) (hx.comp contDiff_fst.contMDiff)
    (fun s _ ↦ (hfix s).symm) (fun s _ ↦ hper s) p hp, rectangleIntegral_comp_fst, neg_zero]

/-- **The reflected family sweeps the same area in the opposite reading.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom`, the area transgression of the torus
class of `p`, its area `∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds` in the orientation `dt ∧ ds`, is the integral
`∫_v σ` over the unit square, in the orientation `ds ∧ dt`, of the reflected map
`v (s, t) = u (-s, t)`. -/
theorem areaTransgression_torusClassHom_eq_rectangleIntegral_comp_prodMap_neg_id
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t)))
    (hper : ∀ s t, u (s + 1, t) = u (s, t)) {γ : SeamedPath φ.toHomeomorph.symm}
    (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (s, t)) :
    areaTransgression hσ hσc (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      rectangleIntegral σ.val (u ∘ Prod.map Neg.neg id) (0, 0) (1, 1) := by
  have hdu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u := hu.mdifferentiable (by simp)
  -- By periodicity in `s`, the integral of `u` over `[-1, 0] × [0, 1]` is that over the unit
  -- square.
  have hshift := rectangleIntegral_comp_add_right σ.val hdu (1, 0) (-1, 0) (0, 1)
  have hu1 : (fun z : ℝ × ℝ ↦ u (z + (1, 0))) = u :=
    funext fun ⟨s, t⟩ ↦ by rw [Prod.mk_add_mk, add_zero, hper]
  rw [hu1] at hshift
  norm_num at hshift
  rw [areaTransgression_torusClassHom hσ hσc hu hseam hper p hp,
    rectangleIntegral_comp_prodMap_neg_id σ.val hdu, neg_zero,
    rectangleIntegral_symm_fst σ.val u (-1), hshift]

end TauCeti.SmoothMappingTorus
