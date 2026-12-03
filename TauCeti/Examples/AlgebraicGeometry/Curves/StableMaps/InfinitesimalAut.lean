/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Automorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling

/-!
# An infinitesimal automorphism of a constant map from the projective line

Over a nontrivial commutative ring `k`, the constant map from `(ℙ¹_k; 0, ∞)` has a nontrivial
infinitesimal automorphism. On the trivial first-order deformation `ℙ¹_{k[ε]}` of the source, the
scaling `[x₀ : x₁] ↦ [(1 + ε) x₀ : x₁]` fixes the markings `0 = [1 : 0]` and `∞ = [0 : 1]`,
reduces to the identity modulo `ε`, and is not the identity. In the affine coordinate
`t = x₀ / x₁` of the chart `D₊(X₁)` it is `t ↦ (1 + ε) t = t + ε · t`, the first-order flow of
the vector field `t ∂/∂t`, which vanishes at the two markings, `t = ∞` and `t = 0`. Since every
automorphism of the source commutes with a constant map
(`TauCeti.AlgebraicGeometry.PrestableMap.autConstMulEquiv`), it is an infinitesimal
automorphism of the constant map. This matches the dual graph of the constant map: its only
component is contracted, of genus zero, with two special points, so the map is not stable.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.StableMapsProjectiveLine

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [CommRing k]

/-- The markings `0 = [1 : 0]` and `∞ = [0 : 1]` of `ℙ¹_k`. -/
def zeroInfinity : Fin 2 → (Spec (.of k) ⟶ projectiveLine k) :=
  ![polynomialPoint k (RingHom.id k) 0 0, infinitySection k]

/-- Both markings are points with coordinate zero in a polynomial chart. -/
theorem zeroInfinity_eq (i : Fin 2) :
    zeroInfinity k i = polynomialPoint k (RingHom.id k) i 0 := by
  fin_cases i <;> simp [zeroInfinity]

/-- The projective line with the two markings `0` and `∞`. -/
def projectiveLineZeroInfinity : PointedPrestableFamily (Spec (.of k)) 2 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) (zeroInfinity k)
    (fun i ↦ by simp [zeroInfinity_eq, polynomialPoint_over]) fun i j hij ↦ by
      -- `0` lies in the chart `D₊(X₀)`, which misses `∞`.
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      fin_cases i <;> fin_cases j <;> simp only [zeroInfinity] at hy
      · exact absurd rfl hij
      · exact infinitySection_notMem_range_polynomialChartι k y
          (hy ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ x)
      · exact infinitySection_notMem_range_polynomialChartι k x
          (hy.symm ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ y)
      · exact absurd rfl hij

/-- The unit `1 + ε` of the dual numbers. -/
def onePlusEps : (DualNumber k)ˣ where
  val := (1 + DualNumber.eps : DualNumber k)
  inv := 1 - DualNumber.eps
  val_inv := by linear_combination (-1 : DualNumber k) * DualNumber.eps_mul_eps (R := k)
  inv_val := by linear_combination (-1 : DualNumber k) * DualNumber.eps_mul_eps (R := k)

/-- The value of the unit `onePlusEps` is `1 + ε`. -/
@[simp]
theorem coe_onePlusEps : (onePlusEps k : DualNumber k) = 1 + DualNumber.eps := rfl

/-- The unit `1 + ε` is not `1` over a nontrivial ring. -/
theorem onePlusEps_ne_one [Nontrivial k] : (onePlusEps k : DualNumber k) ≠ 1 := fun h ↦ by
  simpa using congr(TrivSqZeroExt.snd $h)

/-- The structure morphism `Spec k[ε] ⟶ Spec k`. -/
abbrev dualNumberBase : Spec (.of (DualNumber k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))

/-- The identification of the source of the trivial first-order deformation of
`(ℙ¹_k; 0, ∞)` with `ℙ¹_{k[ε]}`. -/
def deformationIso :
    ((projectiveLineZeroInfinity k).pullback (dualNumberBase k)).total ≅
      projectiveLine (DualNumber k) :=
  (projectiveLineZeroInfinity k).pullbackIsoProjectiveLine (Iso.refl _) (Category.id_comp _)

@[reassoc]
theorem deformationIso_hom_baseChangeProjection :
    (deformationIso k).hom ≫ baseChangeProjection k (DualNumber k) =
      Limits.pullback.fst (projectiveLineZeroInfinity k).toBase (dualNumberBase k) :=
  (PointedPrestableFamily.pullbackIsoProjectiveLine_hom_baseChangeProjection ..).trans
    (Category.comp_id _)

@[reassoc]
theorem deformationIso_hom_comp :
    (deformationIso k).hom ≫ (projectiveLine (DualNumber k) ↘ Spec (.of (DualNumber k))) =
      ((projectiveLineZeroInfinity k).pullback (dualNumberBase k)).toBase :=
  PointedPrestableFamily.pullbackIsoProjectiveLine_hom_comp ..

/-- Each marking of the trivial first-order deformation is the point with coordinate zero in the
corresponding chart of `ℙ¹_{k[ε]}`. -/
theorem marking_deformationIso_hom (i : Fin 2) :
    ((projectiveLineZeroInfinity k).pullback (dualNumberBase k)).marking i ≫
        (deformationIso k).hom =
      polynomialPoint (DualNumber k) (RingHom.id _) i 0 := by
  apply (isPullback_baseChangeProjection k (DualNumber k)).hom_ext
  · rw [Category.assoc, deformationIso_hom_baseChangeProjection,
      polynomialPoint_comp_baseChangeProjection]
    refine (PointedPrestableFamily.pullback_marking_fst _ _ i).trans ?_
    -- The markings of `projectiveLineZeroInfinity k` are `zeroInfinity k` by definition.
    change dualNumberBase k ≫ zeroInfinity k i = _
    rw [zeroInfinity_eq, SpecMap_polynomialPoint, map_zero, RingHom.comp_id, RingHom.id_comp]
  · rw [Category.assoc, deformationIso_hom_comp, PointedPrestableFamily.marking_comp_toBase,
      polynomialPoint_over]
    simp

/-- The automorphism `[x₀ : x₁] ↦ [(1 + ε) x₀ : x₁]` of the trivial first-order deformation of
`(ℙ¹_k; 0, ∞)`. In the affine coordinate `t = x₀ / x₁` it is `t ↦ (1 + ε) t`, the first-order
flow of the vector field `t ∂/∂t`, which vanishes at both markings. -/
def scalingAut : Aut ((projectiveLineZeroInfinity k).pullback (dualNumberBase k)) :=
  .of <| PointedPrestableFamily.isoMk
    (deformationIso k ≪≫ scalingBy (DualNumber k) (onePlusEps k) ≪≫ (deformationIso k).symm)
    (by
      have h : (deformationIso k).inv ≫
          ((projectiveLineZeroInfinity k).pullback (dualNumberBase k)).toBase =
            (projectiveLine (DualNumber k) ↘ Spec (.of (DualNumber k))) := by
        rw [Iso.inv_comp_eq, deformationIso_hom_comp]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [h, scalingBy_hom_over, deformationIso_hom_comp])
    fun i ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom]
      rw [reassoc_of% marking_deformationIso_hom, scalingBy_fixes_polynomialPoint_zero_assoc,
        ← marking_deformationIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem scalingAut_asIso_hom_hom :
    (scalingAut k).asIso.hom.hom = (deformationIso k).hom ≫
      (scalingBy (DualNumber k) (onePlusEps k)).hom ≫ (deformationIso k).inv := by
  simp [scalingAut]

/-- The scaling automorphism reduces to the identity modulo `ε`. -/
theorem dualNumberDeformationι_scalingAut :
    dualNumberDeformationι (projectiveLineZeroInfinity k).toBase ≫
        (scalingAut k).asIso.hom.hom =
      dualNumberDeformationι (projectiveLineZeroInfinity k).toBase := by
  -- The source `(projectiveLineZeroInfinity k).total` of `dualNumberDeformationι` is `ℙ¹_k` only
  -- by definition, so `rw` and `simp` cannot match `Category.assoc` against these composites:
  -- the reassociations below are explicit `Category.assoc` steps.
  have h := comp_scalingBy_eq_self (TrivSqZeroExt.fstHom k k k).toRingHom
    (by ext; simp) (onePlusEps k) (by simp)
    (dualNumberDeformationι (projectiveLineZeroInfinity k).toBase ≫ (deformationIso k).hom :
      projectiveLine k ⟶ _)
    ((Category.assoc _ _ _).trans <| (congrArg _ (deformationIso_hom_baseChangeProjection k)).trans
      (dualNumberDeformationι_fst _))
    ((Category.assoc _ _ _).trans <| (congrArg _ (deformationIso_hom_comp k)).trans
      (dualNumberDeformationι_snd _))
  rw [scalingAut_asIso_hom_hom]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (deformationIso k).inv) h).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (deformationIso k).hom_inv_id).trans (Category.comp_id _)))))

/-- The scaling automorphism is not the identity. -/
theorem scalingAut_ne_one [Nontrivial k] : scalingAut k ≠ 1 := by
  intro h
  have h' := congr((deformationIso k).inv ≫ ($h).asIso.hom.hom ≫ (deformationIso k).hom)
  simp only [scalingAut_asIso_hom_hom, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at h'
  exact scalingBy_hom_ne_id _ (onePlusEps_ne_one k) (h'.trans (by simp))

/-- **The constant map from `(ℙ¹_k; 0, ∞)` has a nontrivial infinitesimal automorphism**: the
scaling `t ↦ (1 + ε) t`, coming from the vector field `t ∂/∂t`, which vanishes at both
markings. -/
example [Nontrivial k] {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (σ : Spec (.of k) ⟶ V)
    (hσ : σ ≫ q = 𝟙 _) :
    Nontrivial (PrestableMap.const (projectiveLineZeroInfinity k) σ hσ).infinitesimalAut :=
  ⟨⟨⟨_, (PrestableMap.autConstMulEquiv_symm_mem_infinitesimalAut_iff _ σ hσ
      (scalingAut k)).2 (dualNumberDeformationι_scalingAut k)⟩, 1, fun h ↦ scalingAut_ne_one k
        ((MulEquiv.map_eq_one_iff _).1 congr(Subtype.val $h))⟩⟩

end TauCeti.Examples.StableMapsProjectiveLine
