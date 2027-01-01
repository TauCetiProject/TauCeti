/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
public import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Congruences of the upper half-space models

A linear isometry `e : E ≃ₗᵢ[ℝ] F` between real inner product spaces acts on the upper half-space
models `UpperHalfSpace E` and `UpperHalfSpace F` by
`(x, t) ↦ (e x, t)`. It preserves the hyperbolic metric `(‖dx‖² + dt²) / t²`, because `e` preserves
the Euclidean inner product of the horizontal factor and fixes the height. This is the general
half-space congruence of the Kleinian groups roadmap (§0.2): every upper half-space model is
isometric to every other one of the same dimension, and in particular the complex model `ℍ³` is
isometric to the hyperbolic model geometry `TauCeti.ModelGeometry.hyperbolic`.

The results are:

* `TauCeti.UpperHalfSpace.congr`: the congruence as a `RiemannianIsometry`, with its point and
  height formulas (`coe_congr_apply`, `height_congr_apply`), its differential
  (`tangentSpaceCastModel_mfderiv_congr`), and its functoriality (`congr_refl`, `congr_trans`,
  `congr_symm`).
* `TauCeti.UpperHalfSpace.measurePreserving_congr`: a congruence preserves the hyperbolic volume.
* `TauCeti.UpperHalfSpace.congrModelHyperbolic`: the complex model is isometric to
  `TauCeti.ModelGeometry.hyperbolic.Space` through `Complex.orthonormalBasisOneI`.
* `TauCeti.UpperHalfSpace.pslToIsomModelHyperbolic`: the Möbius action of `PSL(2, ℂ)` transported
  along the congruence to the isometry group of the hyperbolic model geometry, with its
  equivariance (`pslToIsomModelHyperbolic_apply`) and injectivity
  (`pslToIsomModelHyperbolic_injective`).

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019),
  §4.6 (the upper half-space model).
* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1 (Möbius transformations and upper half-space models).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold MatrixGroups

namespace TauCeti

namespace UpperHalfSpace

/-! ### The congruence of half-space models -/

section CongruenceMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A linear isometry `e : E ≃ₗᵢ[ℝ] F` acts on the upper half-space by
`(x, t) ↦ (e x, t)`: it is the congruence of the Euclidean horizontal factors. -/
private def congrMap (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) : UpperHalfSpace F :=
  mk (LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ) (x : WithLp 2 (E × ℝ))) (by
    simpa [LinearIsometryEquiv.withLpProdCongr_apply] using height_pos x)

/-- The underlying ambient map of `congrMap e` is `withLpProdCongr e (refl)`. -/
private theorem coe_congrMap (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) :
    (congrMap e x : WithLp 2 (F × ℝ)) =
      LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ) (x : WithLp 2 (E × ℝ)) :=
  coe_mk _ _

omit [NormedSpace ℝ E] in
/-- Reassembling the pair of horizontal and vertical coordinates of an upper half-space point. -/
private theorem toLp_fst_snd (x : UpperHalfSpace E) :
    WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, height x) = (x : WithLp 2 (E × ℝ)) := by
  rw [← snd_coe, ← WithLp.toLp_ofLp (p := 2) (V := E × ℝ) (x : WithLp 2 (E × ℝ))]
  congr 1

/-- A congruence preserves the height. -/
private theorem height_congrMap (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) :
    height (congrMap e x) = height x := by
  rw [← snd_coe, ← snd_coe, coe_congrMap]
  simp [LinearIsometryEquiv.withLpProdCongr_apply]

/-- The congruence map is the identity for the identity linear isometry. -/
private theorem congrMap_refl {e : E ≃ₗᵢ[ℝ] E} (he : e = .refl ℝ E) (x : UpperHalfSpace E) :
    congrMap e x = x := by
  subst he
  apply UpperHalfSpace.ext
  rw [coe_congrMap]
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]
  rw [snd_coe]
  exact toLp_fst_snd x

/-- Congruences compose: the composition of the congruences of `e` and `e'` is the congruence of
`e.trans e'`. -/
private theorem congrMap_congrMap (e : E ≃ₗᵢ[ℝ] F) (e' : F ≃ₗᵢ[ℝ] G) (x : UpperHalfSpace E) :
    congrMap e' (congrMap e x) = congrMap (e.trans e') x := by
  apply UpperHalfSpace.ext
  rw [coe_congrMap, coe_congrMap, coe_congrMap]
  simp [LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.trans_apply]

/-- The inverse of a congruence is the congruence of the inverse linear isometry. -/
private theorem congrMap_symm_congrMap (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) :
    congrMap e.symm (congrMap e x) = x := by
  rw [congrMap_congrMap]
  apply UpperHalfSpace.ext
  rw [coe_congrMap]
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.coe_refl, id_eq]
  rw [snd_coe]
  exact toLp_fst_snd x

/-- The ambient map of `congrMap e` composed with the inclusion is `withLpProdCongr e (refl)`
composed with the inclusion. -/
private theorem coe_comp_congrMap (e : E ≃ₗᵢ[ℝ] F) :
    (coe ∘ congrMap e) =
      (fun p : WithLp 2 (E × ℝ) ↦
        LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ) p) ∘ coe :=
  funext (coe_congrMap e)

/-- A congruence is smooth as a map of manifolds. -/
private theorem contMDiff_congrMap (e : E ≃ₗᵢ[ℝ] F) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) n (congrMap e) := by
  refine contMDiff_coe_comp_iff.1 ?_
  rw [coe_comp_congrMap]
  have h : ContDiff ℝ n (LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)) :=
    (LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)).contDiff
  exact h.contMDiff.comp (contMDiff_coe.of_le le_top)

/-- The differential of a congruence is the linear isometry `withLpProdCongr e (refl)`. -/
private theorem tangentSpaceCastModel_mfderiv_congrMap (e : E ≃ₗᵢ[ℝ] F)
    (x : UpperHalfSpace E) (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (F × ℝ)) (congrMap e x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) (congrMap e) x v) =
      LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v) := by
  have hA : HasFDerivAt (fun p : WithLp 2 (E × ℝ) ↦
      LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ) p)
      ((LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)).toContinuousLinearEquiv :
        WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (F × ℝ)) (x : WithLp 2 (E × ℝ)) :=
    (LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ)).toContinuousLinearEquiv.hasFDerivAt
  exact tangentSpaceCastModel_mfderiv_apply hA (coe_comp_congrMap e) v

end CongruenceMap

/-! ### The congruence as a Riemannian isometry -/

section Congruence

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **The half-space congruence**: a linear isometry `e : E ≃ₗᵢ[ℝ] F` induces the Riemannian
isometry `(x, t) ↦ (e x, t)` of the upper half-space models. -/
def congr (e : E ≃ₗᵢ[ℝ] F) :
    RiemannianIsometry 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ))
      (UpperHalfSpace E) (UpperHalfSpace F) where
  toFun := congrMap e
  invFun := congrMap e.symm
  left_inv := congrMap_symm_congrMap e
  right_inv x := by
    have h := congrMap_symm_congrMap e.symm x
    rwa [LinearIsometryEquiv.symm_symm] at h
  contMDiff_toFun := contMDiff_congrMap e
  contMDiff_invFun := contMDiff_congrMap e.symm
  inner_mfderiv' x v w := by
    change inner ℝ
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) (congrMap e) x v)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) (congrMap e) x w) =
      inner ℝ v w
    rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_congrMap,
      tangentSpaceCastModel_mfderiv_congrMap, height_congrMap,
      LinearIsometryEquiv.inner_map_map]

/-- The congruence is `(x, t) ↦ (e x, t)` on the ambient coordinates. -/
@[simp]
theorem coe_congr_apply (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) :
    (congr e x : WithLp 2 (F × ℝ)) =
      LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℝ ℝ) (x : WithLp 2 (E × ℝ)) :=
  coe_congrMap e x

/-- The congruence preserves the height. -/
@[simp]
theorem height_congr_apply (e : E ≃ₗᵢ[ℝ] F) (x : UpperHalfSpace E) :
    height (congr e x) = height x :=
  height_congrMap e x

/-- The congruence of the identity isometry is the identity. -/
@[simp]
theorem congr_refl : congr (.refl ℝ E) = 1 := by
  apply RiemannianIsometry.ext
  intro x
  rw [RiemannianIsometry.one_apply]
  exact congrMap_refl (e := .refl ℝ E) rfl x

/-- Congruences compose: the composite of `congr e` and `congr e'` is `congr (e.trans e')`. -/
@[simp]
theorem congr_trans (e : E ≃ₗᵢ[ℝ] F) (e' : F ≃ₗᵢ[ℝ] G) :
    (congr e).trans (congr e') = congr (e.trans e') := by
  apply RiemannianIsometry.ext
  intro x
  rw [RiemannianIsometry.trans_apply]
  exact congrMap_congrMap e e' x

/-- The inverse of a congruence is the congruence of the inverse linear isometry. -/
@[simp]
theorem congr_symm (e : E ≃ₗᵢ[ℝ] F) : (congr e).symm = congr e.symm := by
  apply RiemannianIsometry.ext
  intro x
  simp only [RiemannianIsometry.coe_symm]
  rfl

/-- The congruence fixes the base point `(0, 1)`. -/
@[simp]
theorem congr_basePoint (e : E ≃ₗᵢ[ℝ] F) :
    congr e (basePoint : UpperHalfSpace E) = (basePoint : UpperHalfSpace F) := by
  apply UpperHalfSpace.ext
  rw [coe_congr_apply]
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]
  simp [coe_basePoint]

/-- A congruence intertwines similarities: conjugating a similarity `(c, A, b)` of
`UpperHalfSpace E` by `congr e` gives the similarity `(c, e⁻¹ A e, e b)` of `UpperHalfSpace F`. -/
theorem congr_similarity (e : E ≃ₗᵢ[ℝ] F) (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) :
    congr e (similarity c hc A b x) =
      similarity c hc ((e.symm.trans A).trans e) (e b) (congr e x) := by
  apply UpperHalfSpace.ext
  simp only [coe_congr_apply, coe_similarity_apply, height_congr_apply,
    LinearIsometryEquiv.withLpProdCongr_apply,
    LinearIsometryEquiv.coe_refl, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, id_eq, WithLp.toLp_fst, WithLp.toLp_snd,
    map_add, map_smul]

end Congruence

/-! ### Congruences preserve the hyperbolic volume -/

section Volume

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A congruence preserves the hyperbolic volume**: the congruence `congr e` is measure-preserving
for the Riemannian volume on the upper half-space models. -/
theorem measurePreserving_congr (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (congr e) (volume : Measure (UpperHalfSpace E))
      (volume : Measure (UpperHalfSpace F)) := by
  simpa only [volume_eq_riemannianVolume] using (congr e).measurePreserving_riemannianVolume

/-- A congruence preserves the hyperbolic volume of the preimage of a measurable set. -/
theorem volume_congr_preimage (e : E ≃ₗᵢ[ℝ] F) {s : Set (UpperHalfSpace F)}
    (hs : MeasurableSet s) :
    volume (congr e ⁻¹' s) = volume s := by
  rw [← Measure.map_apply (measurePreserving_congr e).measurable hs,
    (measurePreserving_congr e).map_eq]

end Volume

/-! ### The hyperbolic model geometry -/

/-- **The half-space congruence for the complex model**: through the real orthonormal basis
`Complex.orthonormalBasisOneI` of `ℂ`, the complex upper half-space `ℍ³` is isometric to the
hyperbolic model geometry `TauCeti.ModelGeometry.hyperbolic.Space`. -/
def congrModelHyperbolic :
    RiemannianIsometry 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) TauCeti.ModelGeometry.hyperbolic.model
      (UpperHalfSpace ℂ) TauCeti.ModelGeometry.hyperbolic.Space :=
  congr Complex.orthonormalBasisOneI.repr

/-- The congruence to the hyperbolic model geometry preserves heights. -/
@[simp]
theorem height_congrModelHyperbolic_apply (x : UpperHalfSpace ℂ) :
    height (congrModelHyperbolic x) = height x :=
  height_congr_apply _ x

/-- The congruence to the hyperbolic model geometry sends `(w, t)` to `(e w, t)` for the linear
isometry `Complex.orthonormalBasisOneI.repr`. -/
@[simp]
theorem coe_congrModelHyperbolic_apply (x : UpperHalfSpace ℂ) :
    (congrModelHyperbolic x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      LinearIsometryEquiv.withLpProdCongr 2 Complex.orthonormalBasisOneI.repr (.refl ℝ ℝ)
        (x : WithLp 2 (ℂ × ℝ)) :=
  coe_congr_apply _ x

/-- On the horizontal coordinate, the congruence to the hyperbolic model geometry is the real
orthonormal-basis identification `Complex.orthonormalBasisOneI.repr`. -/
@[simp]
theorem fst_congrModelHyperbolic_apply (x : UpperHalfSpace ℂ) :
    ((congrModelHyperbolic x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).fst) =
      Complex.orthonormalBasisOneI.repr (x : WithLp 2 (ℂ × ℝ)).fst := by
  rw [coe_congrModelHyperbolic_apply, LinearIsometryEquiv.withLpProdCongr_apply]
  simp

/-- The congruence to the hyperbolic model geometry is measure-preserving for the hyperbolic
volume. -/
theorem measurePreserving_congrModelHyperbolic :
    MeasurePreserving congrModelHyperbolic (volume : Measure (UpperHalfSpace ℂ))
      (volume : Measure TauCeti.ModelGeometry.hyperbolic.Space) :=
  measurePreserving_congr _

/-! ### The transported Möbius action -/

section Transport

/-- Conjugating an isometry of `ℍ³` by the half-space congruence and back returns it. -/
private theorem congrModelHyperbolic_conj
    (P : Isom 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ)) :
    congrModelHyperbolic.trans ((congrModelHyperbolic.symm.trans
      (P.trans congrModelHyperbolic)).trans congrModelHyperbolic.symm) = P := by
  rw [RiemannianIsometry.trans_assoc, RiemannianIsometry.trans_assoc,
    RiemannianIsometry.self_trans_symm, RiemannianIsometry.trans_refl]
  rw [← RiemannianIsometry.trans_assoc, RiemannianIsometry.self_trans_symm,
    RiemannianIsometry.refl_trans]

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³`, transported to the hyperbolic model geometry along
the half-space congruence: `g` acts on the model space as `congrHyperbolic ∘ (g • ·) ∘
congrHyperbolic⁻¹`. -/
def pslToIsomModelHyperbolic :
    PSL(2, ℂ) →* Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space :=
  MonoidHom.mk' (fun g =>
    congrModelHyperbolic.symm.trans ((pslToIsom g).trans congrModelHyperbolic)) (by
      intro g h
      ext x
      simp only [RiemannianIsometry.mul_apply, RiemannianIsometry.trans_apply,
        RiemannianIsometry.symm_apply_apply, map_mul, RiemannianIsometry.mul_apply])

/-- The transported Möbius action agrees with the Möbius action after the half-space
congruence: `congrModelHyperbolic (g • p) = pslToIsomModelHyperbolic g (congrModelHyperbolic p)`. -/
@[simp]
theorem pslToIsomModelHyperbolic_apply (g : PSL(2, ℂ)) (p : UpperHalfSpace ℂ) :
    pslToIsomModelHyperbolic g (congrModelHyperbolic p) = congrModelHyperbolic (g • p) := by
  simp only [pslToIsomModelHyperbolic, MonoidHom.mk'_apply,
    RiemannianIsometry.trans_apply, RiemannianIsometry.symm_apply_apply, pslToIsom_apply]

/-- The transported Möbius action is injective: the half-space congruence identifies `PSL(2, ℂ)`
with a subgroup of the isometry group of the hyperbolic model geometry. -/
theorem pslToIsomModelHyperbolic_injective : Function.Injective pslToIsomModelHyperbolic := by
  intro g h hgh
  apply pslToIsom_injective
  have hΦ : ∀ g : PSL(2, ℂ), pslToIsomModelHyperbolic g =
      congrModelHyperbolic.symm.trans
        ((pslToIsom g).trans congrModelHyperbolic) := by
    intro g
    simp only [pslToIsomModelHyperbolic, MonoidHom.mk'_apply]
  have h' : congrModelHyperbolic.trans
        ((congrModelHyperbolic.symm.trans
          ((pslToIsom g).trans congrModelHyperbolic)).trans
            congrModelHyperbolic.symm) =
      congrModelHyperbolic.trans
        ((congrModelHyperbolic.symm.trans
          ((pslToIsom h).trans congrModelHyperbolic)).trans
            congrModelHyperbolic.symm) := by
    rw [← hΦ g, ← hΦ h, hgh]
  rwa [congrModelHyperbolic_conj, congrModelHyperbolic_conj] at h'

/-- The inverse congruence intertwines the transported Möbius action with the original one. -/
theorem congrModelHyperbolic_symm_pslToIsomModelHyperbolic (g : PSL(2, ℂ))
    (q : TauCeti.ModelGeometry.hyperbolic.Space) :
    congrModelHyperbolic.symm (pslToIsomModelHyperbolic g q) =
      g • (congrModelHyperbolic.symm q) := by
  have h := pslToIsomModelHyperbolic_apply g (congrModelHyperbolic.symm q)
  simpa using congrArg congrModelHyperbolic.symm h

/-- The transported Möbius action on the hyperbolic model geometry is the conjugate of the Möbius
action on `ℍ³` by the half-space congruence: for every `q`,
`pslToIsomModelHyperbolic g q = congrModelHyperbolic (g • congrModelHyperbolic.symm q)`. -/
@[simp]
theorem pslToIsomModelHyperbolic_apply_model (g : PSL(2, ℂ))
    (q : TauCeti.ModelGeometry.hyperbolic.Space) :
    pslToIsomModelHyperbolic g q =
      congrModelHyperbolic (g • congrModelHyperbolic.symm q) := by
  have h := congrModelHyperbolic_symm_pslToIsomModelHyperbolic g q
  simpa using congrArg congrModelHyperbolic h

/-- The image of a subgroup of `PSL(2, ℂ)` under the transported Möbius action, as a subgroup of the
isometry group of the hyperbolic model geometry. -/
def subgroupModelHyperbolic (Γ : Subgroup PSL(2, ℂ)) :
    Subgroup (Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space) :=
  Γ.map pslToIsomModelHyperbolic

/-- An isometry of the hyperbolic model geometry lies in `subgroupModelHyperbolic Γ` exactly when
it is the image of an element of `Γ` under the transported Möbius action. -/
theorem mem_subgroupModelHyperbolic {Γ : Subgroup PSL(2, ℂ)}
    {Φ : Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space} :
    Φ ∈ subgroupModelHyperbolic Γ ↔ ∃ g ∈ Γ, pslToIsomModelHyperbolic g = Φ :=
  Subgroup.mem_map

end Transport

/-! ### Kleinian groups on the hyperbolic model geometry -/

section Kleinian

/-- An equivariant homeomorphism transfers proper discontinuity of a group action. -/
private theorem properlyDiscontinuousSMul_of_equivariant_homeomorph
    {G H X Y : Type*} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] (φ : G ≃* H) (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x)
    (hproper : ProperlyDiscontinuousSMul G X) : ProperlyDiscontinuousSMul H Y := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have hfin := hproper.finite_disjoint_inter_image
    (Γ := G) (K := e.symm '' K) (L := e.symm '' L)
    (hK.image e.symm.continuous) (hL.image e.symm.continuous)
  refine (hfin.image φ).subset ?_
  rintro h ⟨y, ⟨k, hk, rfl⟩, hyL⟩
  have hsymm : (φ.symm h) • e.symm k = e.symm (h • k) := by
    rw [eq_comm, e.symm_apply_eq, he, φ.apply_symm_apply, e.apply_symm_apply]
  exact ⟨φ.symm h, ⟨e.symm (h • k), ⟨e.symm k, ⟨k, hk, rfl⟩, hsymm⟩, ⟨h • k, hyL, rfl⟩⟩,
    by simp⟩

/-- An equivariant homeomorphism transfers freeness of a group action. -/
private theorem isCancelSMul_of_equivariant_homeomorph
    {G H X Y : Type*} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] (φ : G ≃* H) (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x)
    (hfree : IsCancelSMul G X) : IsCancelSMul H Y where
  left_cancel' a b c h := by
    have := congrArg (fun x => a⁻¹ • x) h
    simpa using this
  right_cancel' a b c h := by
    have hinv : ∀ (h : H) (y : Y), e.symm (h • y) = φ.symm h • e.symm y := by
      intro h y
      apply e.injective
      rw [e.apply_symm_apply]
      simpa using (he (φ.symm h) (e.symm y)).symm
    have h' := congrArg e.symm h
    rw [hinv, hinv] at h'
    have h1 : φ.symm a = φ.symm b := hfree.right_cancel' _ _ _ h'
    simpa using congrArg φ h1

/-- A subgroup of `PSL(2, ℂ)` whose stabilizers in `ℍ³` are trivial acts freely. -/
private theorem isCancelSMul_of_stabilizer_eq_bot (Γ : Subgroup PSL(2, ℂ))
    (hfree : ∀ p : UpperHalfSpace ℂ, MulAction.stabilizer Γ p = ⊥) :
    IsCancelSMul Γ (UpperHalfSpace ℂ) where
  left_cancel' a b c h := by
    have := congrArg (fun x => a⁻¹ • x) h
    simpa using this
  right_cancel' a b c h := by
    have h' : (a : PSL(2, ℂ)) • c = (b : PSL(2, ℂ)) • c := by
      simpa only [Subgroup.smul_def] using h
    have hmem : a⁻¹ * b ∈ MulAction.stabilizer Γ c := by
      rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv,
        mul_smul, ← h', inv_smul_smul]
    rw [hfree c] at hmem
    have h1 : a⁻¹ * b = 1 := by simpa using hmem
    calc a = a * (a⁻¹ * b) := by rw [h1, mul_one]
      _ = b := by rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The isomorphism `Γ ≃* subgroupModelHyperbolic Γ` induced by the transported Möbius action. -/
private def subgroupModelHyperbolicEquiv (Γ : Subgroup PSL(2, ℂ)) :
    Γ ≃* subgroupModelHyperbolic Γ :=
  Subgroup.equivMapOfInjective Γ pslToIsomModelHyperbolic pslToIsomModelHyperbolic_injective

/-- The half-space congruence as a homeomorphism of the model spaces. -/
private def congrModelHyperbolicHomeomorph :
    UpperHalfSpace ℂ ≃ₜ TauCeti.ModelGeometry.hyperbolic.Space :=
  congrModelHyperbolic.toDiffeomorph.toHomeomorph

/-- The half-space congruence is equivariant for the Möbius action on `ℍ³` and the transported
action on the hyperbolic model geometry. -/
private theorem congrModelHyperbolicHomeomorph_smul (γ : PSL(2, ℂ))
    (p : UpperHalfSpace ℂ) :
    congrModelHyperbolicHomeomorph (γ • p) =
      pslToIsomModelHyperbolic γ (congrModelHyperbolicHomeomorph p) := by
  simp only [congrModelHyperbolicHomeomorph, RiemannianIsometry.coe_toDiffeomorph,
    Diffeomorph.coe_toHomeomorph]
  exact (pslToIsomModelHyperbolic_apply γ p).symm

/-- The half-space congruence is the inverse of `congrModelHyperbolic` on points of the hyperbolic
model geometry. -/
private theorem congrModelHyperbolicHomeomorph_apply_symm
    (x : TauCeti.ModelGeometry.hyperbolic.Space) :
    congrModelHyperbolicHomeomorph (congrModelHyperbolic.symm x) = x := by
  simp only [congrModelHyperbolicHomeomorph, RiemannianIsometry.coe_toDiffeomorph,
    Diffeomorph.coe_toHomeomorph]
  exact congrModelHyperbolic.apply_symm_apply x

/-- The isomorphism `Γ ≃* subgroupModelHyperbolic Γ` is the transported Möbius action on its
elements. -/
private theorem coe_subgroupModelHyperbolicEquiv_apply (Γ : Subgroup PSL(2, ℂ)) (γ : Γ) :
    (subgroupModelHyperbolicEquiv Γ γ : Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space) =
      pslToIsomModelHyperbolic (γ : PSL(2, ℂ)) :=
  Subgroup.coe_equivMapOfInjective_apply Γ pslToIsomModelHyperbolic
    pslToIsomModelHyperbolic_injective γ

/-- The half-space congruence is equivariant for the action of `Γ` on `ℍ³` and of
`subgroupModelHyperbolic Γ` on the hyperbolic model geometry. -/
private theorem congrModelHyperbolicHomeomorph_equivariant (Γ : Subgroup PSL(2, ℂ))
    (γ : Γ) (p : UpperHalfSpace ℂ) :
    congrModelHyperbolicHomeomorph (γ • p) =
      subgroupModelHyperbolicEquiv Γ γ • congrModelHyperbolicHomeomorph p := by
  rw [Subgroup.smul_def]
  change congrModelHyperbolicHomeomorph ((γ : PSL(2, ℂ)) • p) =
    (subgroupModelHyperbolicEquiv Γ γ : Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space) (congrModelHyperbolicHomeomorph p)
  rw [congrModelHyperbolicHomeomorph_smul, ← coe_subgroupModelHyperbolicEquiv_apply Γ γ]

/-- The transported Möbius action of `PSL(2, ℂ)` on `ModelGeometry.hyperbolic.Space` is properly
discontinuous. -/
theorem properlyDiscontinuousSMul_modelHyperbolic (Γ : Subgroup PSL(2, ℂ))
    (hΓ : Γ.IsTorsionFreeKleinian) :
    ProperlyDiscontinuousSMul (subgroupModelHyperbolic Γ)
      TauCeti.ModelGeometry.hyperbolic.Space := by
  exact properlyDiscontinuousSMul_of_equivariant_homeomorph (subgroupModelHyperbolicEquiv Γ)
    congrModelHyperbolicHomeomorph (congrModelHyperbolicHomeomorph_equivariant Γ)
    hΓ.properlyDiscontinuousSMul

/-- The transported Möbius action of a torsion-free Kleinian group on
`ModelGeometry.hyperbolic.Space` is free. -/
theorem isCancelSMul_modelHyperbolic (Γ : Subgroup PSL(2, ℂ))
    (hΓ : Γ.IsTorsionFreeKleinian) :
    IsCancelSMul (subgroupModelHyperbolic Γ)
      TauCeti.ModelGeometry.hyperbolic.Space := by
  exact isCancelSMul_of_equivariant_homeomorph (subgroupModelHyperbolicEquiv Γ)
    congrModelHyperbolicHomeomorph (congrModelHyperbolicHomeomorph_equivariant Γ)
    (isCancelSMul_of_stabilizer_eq_bot Γ hΓ.stabilizer_eq_bot)

/-- The orbits of `subgroupModelHyperbolic Γ` on the hyperbolic model geometry are the orbits of
`Γ` on `ℍ³`, transported by the half-space congruence. -/
private theorem orbitRel_subgroupModelHyperbolic_iff (Γ : Subgroup PSL(2, ℂ))
    (x y : TauCeti.ModelGeometry.hyperbolic.Space) :
    MulAction.orbitRel (subgroupModelHyperbolic Γ)
        TauCeti.ModelGeometry.hyperbolic.Space x y ↔
      MulAction.orbitRel Γ (UpperHalfSpace ℂ)
        (congrModelHyperbolic.symm x) (congrModelHyperbolic.symm y) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(subgroupModelHyperbolicEquiv Γ).symm h, ?_⟩
    have h1 : congrModelHyperbolicHomeomorph
        (((subgroupModelHyperbolicEquiv Γ).symm h : Γ) •
          congrModelHyperbolic.symm y) = h • y := by
      rw [Subgroup.smul_def]
      change congrModelHyperbolicHomeomorph
        ((((subgroupModelHyperbolicEquiv Γ).symm h : Γ) : PSL(2, ℂ)) •
          congrModelHyperbolic.symm y) =
        (h : Isom TauCeti.ModelGeometry.hyperbolic.model
          TauCeti.ModelGeometry.hyperbolic.Space) y
      rw [congrModelHyperbolicHomeomorph_smul,
        ← coe_subgroupModelHyperbolicEquiv_apply Γ
          ((subgroupModelHyperbolicEquiv Γ).symm h),
        (subgroupModelHyperbolicEquiv Γ).apply_symm_apply,
        congrModelHyperbolicHomeomorph_apply_symm]
    have h2 : ((subgroupModelHyperbolicEquiv Γ).symm h) • congrModelHyperbolic.symm y =
        congrModelHyperbolic.symm (h • y) := by
      apply congrModelHyperbolicHomeomorph.injective
      rw [h1, congrModelHyperbolicHomeomorph_apply_symm]
    exact h2
  · rintro ⟨γ, hγ⟩
    refine ⟨subgroupModelHyperbolicEquiv Γ γ, ?_⟩
    have hγ' : (γ : PSL(2, ℂ)) • congrModelHyperbolic.symm y =
        congrModelHyperbolic.symm x := by
      simpa only [Subgroup.smul_def] using hγ
    have h1 : congrModelHyperbolicHomeomorph
        ((γ : PSL(2, ℂ)) • congrModelHyperbolic.symm y) =
          congrModelHyperbolicHomeomorph (congrModelHyperbolic.symm x) := by
      rw [hγ']
    rw [congrModelHyperbolicHomeomorph_smul,
      ← coe_subgroupModelHyperbolicEquiv_apply Γ γ] at h1
    rw [congrModelHyperbolicHomeomorph_apply_symm,
      congrModelHyperbolicHomeomorph_apply_symm] at h1
    change (subgroupModelHyperbolicEquiv Γ γ : Isom TauCeti.ModelGeometry.hyperbolic.model
      TauCeti.ModelGeometry.hyperbolic.Space) y = x
    exact h1

/-- The inverse congruence on points of the hyperbolic model geometry is the inverse of
`congrModelHyperbolic`. -/
private theorem congrModelHyperbolicHomeomorph_symm_apply
    (x : TauCeti.ModelGeometry.hyperbolic.Space) :
    congrModelHyperbolicHomeomorph.symm x = congrModelHyperbolic.symm x := by
  apply congrModelHyperbolicHomeomorph.injective
  rw [congrModelHyperbolicHomeomorph.apply_symm_apply,
    congrModelHyperbolicHomeomorph_apply_symm]

/-- The orbit spaces of `subgroupModelHyperbolic Γ` and of `Γ` are homeomorphic through the
half-space congruence. -/
private def orbitRelQuotientHomeomorph (Γ : Subgroup PSL(2, ℂ)) :
    MulAction.orbitRel.Quotient (subgroupModelHyperbolic Γ)
        TauCeti.ModelGeometry.hyperbolic.Space ≃ₜ
      MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ) :=
  Homeomorph.Quotient.congr congrModelHyperbolicHomeomorph.symm
    (fun x y => by
      rw [congrModelHyperbolicHomeomorph_symm_apply,
        congrModelHyperbolicHomeomorph_symm_apply]
      exact orbitRel_subgroupModelHyperbolic_iff Γ x y)

/-- **The quotient of `ℍ³` by a torsion-free Kleinian group carries a geometric structure modelled
on `ModelGeometry.hyperbolic`.** The orbit space `Γ ⧸ ℍ³` is homeomorphic to the orbit space of
the transported action on `TauCeti.ModelGeometry.hyperbolic.Space`, which acts freely and properly
discontinuously by isometries; hence it is a hyperbolic `3`-orbifold in the sense of Thurston's
geometric structures. This is the topological half of the quotient-manifold theorem of the
Kleinian groups roadmap (§5.2). -/
theorem hasGeometricStructure_quotient_modelHyperbolic (Γ : Subgroup PSL(2, ℂ))
    (hΓ : Γ.IsTorsionFreeKleinian) :
    HasGeometricStructure (MulAction.orbitRel.Quotient Γ (UpperHalfSpace ℂ))
      TauCeti.ModelGeometry.hyperbolic := by
  have hproper := properlyDiscontinuousSMul_modelHyperbolic Γ hΓ
  have hfree := isCancelSMul_modelHyperbolic Γ hΓ
  have hG : HasGeometricStructure (MulAction.orbitRel.Quotient
      (subgroupModelHyperbolic Γ) TauCeti.ModelGeometry.hyperbolic.Space)
      TauCeti.ModelGeometry.hyperbolic :=
    @hasGeometricStructure_quotient TauCeti.ModelGeometry.hyperbolic
      (subgroupModelHyperbolic Γ) hproper hfree
  exact (Homeomorph.hasGeometricStructure_iff (G := TauCeti.ModelGeometry.hyperbolic)
    (orbitRelQuotientHomeomorph Γ)).mp hG

end Kleinian

end UpperHalfSpace

end TauCeti
