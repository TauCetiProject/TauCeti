/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The canonical class of a symplectic suspension on its topological product model

Let `φ` be an orientation-preserving diffeomorphism of a closed connected oriented surface `M` of
genus `g`, with `det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`, so that its mapping torus `Y_φ` has
`b₁(Y_φ) = 1`, and let `X_φ = (ℝ / ℤ) × Y_φ` carry a block almost complex structure `J`. Its
canonical class `κ = -c₁(T X_φ, J)` (`TauCeti.SmoothMappingTorus.suspensionCanonicalClass`) lives
on the smooth mapping torus `SmoothMappingTorus φ`, while the intersection form of `X_φ`, its
hyperbolic pair, its basis `([ds], [dt])` of `H¹` and its Seiberg–Witten wall class are computed
on the topological product `(ℝ / ℤ) × T_(φ⁻¹)` of the circle with the topological mapping torus
of `φ⁻¹` (`TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass`,
`TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct`). There the canonical class only
enters through the hypothesis `κ = (2g - 2) v` modulo torsion. This file transports `κ` to the
topological model and discharges that hypothesis.

The two models are homeomorphic through `id × h⁻¹`, where `h : Y_φ ≃ₜ T_(φ⁻¹)` is
`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`
(`TauCeti.SmoothMappingTorus.addCircleProdIso`). Under `h` the fibre inclusion of `Y_φ` is the
fibre inclusion of `T_(φ⁻¹)`
(`TauCeti.SmoothMappingTorus.homeomorphMappingTorus_comp_fiberInclusion`), so a class
`v ∈ H²(T_(φ⁻¹); ℤ)` pairing to one with the fibre class pulls back along `h` to a class of
`H²(Y_φ; ℤ)` pairing to one with the fibre class. For that class the canonical class is
`(2g - 2) pr₂^* (h^* v)` modulo torsion
(`TauCeti.SmoothMappingTorus.isOfFinAddOrder_suspensionCanonicalClass_sub_smul`), and pulling back
along `id × h⁻¹` turns `pr₂^* (h^* v)` into `pr₂^* v`. So, on the topological model,

`κ = (2g - 2) pr₂^* v` modulo torsion

(`TauCeti.SmoothMappingTorus.`
`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`).

Take the cup pairing against a fundamental class `[ℝ / ℤ] × y` for which `⟨v ⌣ [dt], y⟩ = 1`, and
put `t = [ds] ⌣ [dt]`. Then `pr₂^* v` and `t` form a hyperbolic pair spanning
`H²((ℝ / ℤ) × T_(φ⁻¹); ℤ)` modulo torsion. For `y = ±[T_(φ⁻¹)]`, with the sign of
`TauCeti.MappingTorus.exists_singularCupPairing_map_intFundamentalClass_baseClass_eq`, the
condition on `y` follows from the pairing of `v` with the fibre. The label arithmetic of
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber` then holds for the actual canonical class
of the suspension:

* every label `e` is `a pr₂^* v + c t` modulo torsion for some integers `a` and `c`
  (`TauCeti.SmoothMappingTorus.exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`),
  and its dimension is `d(e) = e · e - κ · e = 2c(a + 1 - g)`
  (`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`);
* the determinant class `l = 2e - κ` is characteristic
  (`TauCeti.SmoothMappingTorus.isCharacteristic_two_smul_sub_suspensionCanonicalClass`), and the
  wall class of `e` is `q νₛ νₜ` with `q = a + 1 - g`
  (`TauCeti.SmoothMappingTorus.`
  `halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det`);
* if `c ≠ 0` and `d(e) ≥ 0`, then `l · z` has the sign of `c` for every real class `z` with
  `z · z > 0` and `z · t > 0` (`TauCeti.SmoothMappingTorus.`
  `sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos`): the unperturbed
  equations of a nonpullback label of nonnegative dimension lie in one chamber, the same for every
  metric whose self-dual class lies on the side of `t`.

## Main definitions

* `TauCeti.SmoothMappingTorus.addCircleProdIso`: the homeomorphism
  `(ℝ / ℤ) × T_(φ⁻¹) ≅ (ℝ / ℤ) × Y_φ` of the topological product model with the suspension.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`: on the topological
  model, `κ = (2g - 2) pr₂^* v` modulo torsion.
* `TauCeti.SmoothMappingTorus.exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`:
  every label has coordinates `(a, c)` in the hyperbolic pair, and `d(e) = 2c(a + 1 - g)`.
* `TauCeti.SmoothMappingTorus.`
  `halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det`: the wall class of the
  label `e = a v + c t` is `(a + 1 - g) νₛ νₜ`.
* `TauCeti.SmoothMappingTorus.`
  `sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos`: for `c ≠ 0` and
  `d(e) ≥ 0`, the sign of `l · z` is the sign of `c` on the half of the positive cone where
  `z · t > 0`.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
-/

public noncomputable section

open Bundle CategoryTheory MonoidalCategory HomologicalComplex Module
open scoped TensorProduct Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Manifold.Orientation

section Homeomorph

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)

/-- The homeomorphism `id × h⁻¹ : (ℝ / ℤ) × T_(φ⁻¹) ≅ (ℝ / ℤ) × Y_φ` from the product of the circle
with the topological mapping torus of `φ⁻¹` to the symplectic suspension of `φ`, where
`h : Y_φ ≃ₜ T_(φ⁻¹)` is `TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. -/
def addCircleProdIso :
    TopCat.of (AddCircle (1 : ℝ)) ⊗ TopCat.of (MappingTorus φ.toHomeomorph.symm) ≅
      TopCat.of (UnitAddCircle × SmoothMappingTorus φ) :=
  TopCat.isoOfHomeo ((Homeomorph.refl _).prodCongr (homeomorphMappingTorus φ).symm)

@[simp]
theorem addCircleProdIso_hom_apply (x : AddCircle (1 : ℝ) × MappingTorus φ.toHomeomorph.symm) :
    (addCircleProdIso φ).hom x = (x.1, (homeomorphMappingTorus φ).symm x.2) :=
  (rfl)

@[simp]
theorem addCircleProdIso_inv_apply (x : UnitAddCircle × SmoothMappingTorus φ) :
    (addCircleProdIso φ).inv x = (x.1, homeomorphMappingTorus φ x.2) :=
  (rfl)

/-- Followed by the projection to `Y_φ` and the homeomorphism `h : Y_φ ≃ₜ T_(φ⁻¹)`, the map
`id × h⁻¹` is the projection to `T_(φ⁻¹)`. -/
theorem addCircleProdIso_hom_comp_snd :
    (addCircleProdIso φ).hom ≫ TopCat.ofHom (ContinuousMap.snd :
        C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) ≫
      TopCat.ofHom (homeomorphMappingTorus φ).toContinuousMap =
      CartesianMonoidalCategory.snd _ _ := by
  ext x
  exact (homeomorphMappingTorus φ).apply_symm_apply x.2

end Homeomorph

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) p.2)}
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace 𝓘(ℝ, E) p.2),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 (K p v) =
      K (p.1 + (0, 1), φ.symm p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 v))
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)]
  [CompactSpace M]
  [Module.Free ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  [Module.Finite ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
  (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
  (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
    (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
  {v : (TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2}
  (hv : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
    (MappingTorus.incl φ.toHomeomorph.symm) v = 1)
  {g : ℤ} (hg : (haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M) = 2 - 2 * g)

include hφ hKo hdet hv hg in
/-- **The canonical class of a symplectic suspension on its topological product model.** Let `φ`
be an orientation-preserving diffeomorphism of a closed connected oriented surface `M` of genus
`g`, with `det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`, and let every `K_p` induce the orientation of `M`.
Pulled back along `id × h⁻¹ : (ℝ / ℤ) × T_(φ⁻¹) ≅ (ℝ / ℤ) × Y_φ`, the canonical class of the
suspension is `κ = (2g - 2) pr₂^* v` modulo torsion, for every `v ∈ H²(T_(φ⁻¹); ℤ)` pairing to one
with the fibre class. -/
theorem isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul
    [ConnectedSpace M] :
    IsOfFinAddOrder (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G) - (2 * g - 2) •
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
        (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v) := by
  -- Pulled back along `h`, the class `v` pairs to one with the fibre class of `Y_φ`.
  set w := TopCat.singularCohomologyMap (TopCat.ofHom (homeomorphMappingTorus φ).toContinuousMap)
    2 v
  have hw : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
      (fiberInclusion φ) w = 1 := by
    rw [← HomologicalOrientation.evalFundamentalClass_comp]
    exact (congrArg (fun f ↦ (o.toHomologicalOrientation hE).evalFundamentalClass hE
      (ModuleCat.of ℤ ℤ) f v) (homeomorphMappingTorus_comp_fiberInclusion (φ := φ))).trans hv
  -- On `X_φ`, `κ - (2g - 2) pr₂^* w` has finite order; pull it back along `id × h⁻¹`.
  have h := (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2).hom.toAddMonoidHom
    |>.isOfFinAddOrder (isOfFinAddOrder_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hw hg)
  rwa [LinearMap.toAddMonoidHom_coe, map_sub, map_zsmul, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, Category.assoc, addCircleProdIso_hom_comp_snd] at h

section Labels

/- Pullbacks of integral classes are taken in integral cohomology, which carries the `ℤ`-linear
structure `CategoryTheory.Linear.preadditiveIntLinear`. -/
attribute [local instance 1200] Linear.preadditiveIntLinear

variable [PathConnectedSpace M]
  {N E₄ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] [ChartedSpace E₄ N]
  (o₄ : HomologicalOrientation N E₄ 4) (hn : Module.finrank ℝ E₄ = 4)
  (f : C(N, ((TopCat.of (AddCircle (1 : ℝ)) ⊗ TopCat.of (MappingTorus φ.toHomeomorph.symm) :
    TopCat.{0}) : Type)))
  {y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
    (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of (MappingTorus φ.toHomeomorph.symm))}
  (hf : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj
      (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom f)).hom (o₄.intFundamentalClass hn) =
    TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle (1 : ℝ)))
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 1 3 4 rfl (AddCircle.fundamentalClass 1) y)
  (hY : (TopCat.of (MappingTorus φ.toHomeomorph.symm)).singularCupPairing ℤ (p := 2) (q := 1)
    (n := 3) rfl y ((TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomologyEquiv 2 v)
    (MappingTorus.baseClass φ.toHomeomorph.symm) = 1)

include hφ hKo hdet hv hg hf hY in
/-- **The dimension of a label of a symplectic suspension.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`, let the cup pairing
of `(ℝ / ℤ) × T_(φ⁻¹)` be taken against `[ℝ / ℤ] × y` with
`⟨v ⌣ [dt], y⟩ = 1`, and let `t = [ds] ⌣ [dt]`. If the label `e` is `a pr₂^* v + c t` modulo
torsion, its dimension `d(e) = e · e - κ · e`, for the canonical class `κ` of the suspension, is
`2c(a + 1 - g)`. -/
theorem cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1)))) :
    o₄.cupPairing hn f 2 rfl e e -
        o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
          (suspensionCanonicalClass hK hs ht G)) e =
      2 * c * (a + 1 - g) := by
  have hdet' := MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet
  have hvt := (cupPairing_snd_integralCup_integralBasisAddCircleProd _ 1 y o₄ hn f hf hdet' v).trans
    hY
  exact apply_self_sub_apply_canonical_eq (cupPairing_snd_snd_addCircleProd _ 1 y o₄ hn f hf v v)
    (cupPairing_integralCup_integralBasisAddCircleProd_self _ 1 y o₄ hn f hf hdet') hvt
    (((o₄.isSymm_cupPairing hn f even_two rfl).eq _ _).trans hvt) he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf in
/-- **The determinant class of a label of a symplectic suspension is characteristic.** Under the
hypotheses of `TauCeti.SmoothMappingTorus.`
`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`,
for the cup pairing of `(ℝ / ℤ) × T_(φ⁻¹)` against `[ℝ / ℤ] × y` and every label `e`, the class
`l = 2e - κ` is characteristic, for the canonical class `κ` of the suspension. -/
theorem isCharacteristic_two_smul_sub_suspensionCanonicalClass
    (e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2) :
    (o₄.cupPairing hn f 2 rfl).IsCharacteristic ((2 : ℤ) • e -
      TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G)) :=
  isCharacteristic_two_smul_sub (o₄.even_cupPairing_self_addCircleProd hn f y hf)
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf hY in
/-- **The wall class of a label of a symplectic suspension is `q νₛ νₜ`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`, if the
label `e` is `a pr₂^* v + c t` modulo torsion, the half insertion form of `l = 2e - κ`, for the
canonical class `κ` of the suspension, is `q = a + 1 - g` times the determinant form of the basis
`([ds], [dt])` of `H¹((ℝ / ℤ) × T_(φ⁻¹); ℤ)`. -/
theorem halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1)))) :
    o₄.halfCupInsertionForm hn f rfl _
        (isCharacteristic_two_smul_sub_suspensionCanonicalClass hK hs ht G hφ hE hKo hdet hv hg o₄
          hn f hf e) =
      (a + 1 - g) • (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
        (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet)).det :=
  halfCupInsertionForm_two_smul_sub_addCircleProd_eq_smul_det _ 1 y o₄ hn f hf _ hY he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf hY in
/-- **Every label of a symplectic suspension has coordinates, and its dimension.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`,
every class `e ∈ H²((ℝ / ℤ) × T_(φ⁻¹); ℤ)` is `a pr₂^* v + c t` modulo torsion for some integers
`a` and `c`, and then `d(e) = e · e - κ · e = 2c(a + 1 - g)` for the canonical class `κ` of the
suspension. -/
theorem exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq
    (e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2) :
    ∃ a c : ℤ, IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))) ∧
      o₄.cupPairing hn f 2 rfl e e -
          o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
            (suspensionCanonicalClass hK hs ht G)) e =
        2 * c * (a + 1 - g) := by
  -- The monodromy `φ⁻¹` of `T_(φ⁻¹)` preserves the fundamental class of `M`.
  have hψ := φ.symm.mapFundamentalClass_toHomologicalOrientation hE hE o o (by simp)
    fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)
  rw [Diffeomorph.symm_toHomeomorph] at hψ
  obtain ⟨a, c, he⟩ :=
    MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd
      φ.toHomeomorph.symm (o.toHomologicalOrientation hE) hE hψ
      (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) hv e
  exact ⟨a, c, he, cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq hK hs ht G hφ hE hKo
    hdet hv hg o₄ hn f hf hY he⟩

include hφ hKo hdet hv hg hf hY in
/-- **The chamber of a nonpullback label of a symplectic suspension.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`, let the
label `e` be `a pr₂^* v + c t` modulo torsion with `c ≠ 0` and `d(e) = e · e - κ · e ≥ 0`, for the
canonical class `κ` of the suspension. Then `l = 2e - κ` pairs with the sign of `c` with every
class `z` of `𝕜 ⊗[ℤ] H²((ℝ / ℤ) × T_(φ⁻¹); ℤ)` with `z · z > 0` and `z · t > 0`.

For `𝕜 = ℝ` and `z` the class of a self-dual harmonic form of a metric, this says that the
unperturbed equations of `e` lie in the chamber where the wall coordinate has the sign of `-c`. -/
theorem sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))))
    (hc : c ≠ 0)
    (hd : 0 ≤ o₄.cupPairing hn f 2 rfl e e -
      o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G)) e)
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {z : 𝕜 ⊗[ℤ] (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2}
    (hz : 0 < (o₄.cupPairing hn f 2 rfl).baseChange 𝕜 z z)
    (hzt : 0 < (o₄.cupPairing hn f 2 rfl).baseChange 𝕜 z ((1 : 𝕜) ⊗ₜ
      (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))) :
    SignType.sign ((o₄.cupPairing hn f 2 rfl).baseChange 𝕜 ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e -
      TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G))) z) = SignType.sign c := by
  -- The monodromy `φ⁻¹` of `T_(φ⁻¹)` preserves the fundamental class of `M`.
  have hψ := φ.symm.mapFundamentalClass_toHomologicalOrientation hE hE o o (by simp)
    fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)
  rw [Diffeomorph.symm_toHomeomorph] at hψ
  exact sign_baseChange_tmul_two_smul_sub_addCircleProd_apply_of_pos _ 1 y o₄ hn f hf _
    (o.toHomologicalOrientation hE) hE hψ hv hY he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg) hc hd hz hzt

end Labels

end TauCeti.SmoothMappingTorus
