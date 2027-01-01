/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.ModularForms.Adelization.Growth
public import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Adelization.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.Form.Comap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
public import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.NumberTheory.ModularForms.Adelization.DifferentialEquations
import TauCeti.NumberTheory.ModularForms.Adelization.Inverse
import TauCeti.RepresentationTheory.GL2.CompactCartan.CenterFinite

/-!
# The adelization of a modular form is an automorphic form for `GL₂`

Automorphic forms on a reductive group over a number field are functions on the adelic points of the
group, described by its coordinate Hopf algebra. The adelization of a modular form is a function on
the matrices in `GL₂(ℝ) × GL₂(𝔸_f)`. This file identifies the two settings for `GL₂` over `ℚ`, and
proves that the adelization of a modular form is an automorphic form, for the standard data: the
maximal compact subgroup `O(2)` at infinity and the height of the adelic matrix.

Let `J` be an open subgroup of `GL₂(𝔸_f)` with `Ô^× ⊆ det J`, let `η` be a character of `J` with
open kernel, and let `f` be a holomorphic function on the upper half-plane with a smooth adelic lift
`Φ` in weight `k`, of level `J` and character `η`. Each of the conditions on `Φ` comes from a
property of `f`:

* `Φ` is left invariant under `GL₂(ℚ)`, by construction;
* `Φ` transforms by `e^{ikθ}` under the rotations, a subgroup of finite index in `O(2)`, so it is
  finite under `O(2)`;
* `Φ` is an eigenvector of the infinitesimal rotation and, because `f` is holomorphic, of the
  Casimir operator, and the scalar matrices kill it, so it is an eigenvector of the centre of the
  enveloping algebra;
* `Φ` has moderate growth exactly when `f` is bounded at the cusps.

So `Φ` is an automorphic form if and only if `f` is bounded, in weight `k`, at every cusp of the
rational intersection `Γ_J` of the level.

## Main definitions

* `TauCeti.AdelicGL2.smoothFunctionsEquiv`: the smooth functions of finite level on
  `GL₂(ℝ) × GL₂(𝔸_f)` are those on the adelic points of the algebraic group `GL₂` over `ℚ`.

## Main results

* `TauCeti.AdelicGL2.smoothFunctionsEquiv_mem_automorphicForms_iff`: the conditions for an
  automorphic form in terms of matrices.
* `TauCeti.AdelicGL2.IsAdelicLift.isGFinite`, `TauCeti.AdelicGL2.IsAdelicLift.isCenterFinite`: an
  adelic lift is finite under `O(2)`, and under the centre of the enveloping algebra if `f` is
  holomorphic, provided that `J` is open and `det J` contains `Ô^×`.
* `TauCeti.AdelicGL2.IsAdelicLift.smoothFunctionsEquiv_mem_automorphicForms_iff`: a smooth adelic
  lift of a holomorphic function is an automorphic form exactly when the function is bounded at the
  cusps, for `J` and `η` as above.
* `TauCeti.AdelicGL2.smoothFunctionsEquiv_smoothAdelize_level1_mem_automorphicForms`: the
  adelization of a modular form for `Γ₁(N)` is an automorphic form.
* `TauCeti.AdelicGL2.smoothFunctionsEquiv_smoothAdelize_level0_mem_automorphicForms`: the
  adelization at level `Γ₀(N)` of a modular form with nebentypus is an automorphic form.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979), §4.
* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §6.4.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField TauCeti.AdelicPoints UpperHalfPlane
open TauCeti.GeneralLinear (coordinateHopfAlgebra)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator ModularForm NumberField
  NumberField.InfinitePlace.Completion OnePoint TensorProduct

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] InfinitePlace.completionAlgebra

namespace TauCeti

open TauCeti.UpperHalfPlane

namespace AdelicGL2

/-! ### Matrices and points of the algebraic group -/

/-- **Smooth functions of finite level on `GL₂(ℝ) × GL₂(𝔸_f)` as functions on the adelic points of
the algebraic group `GL₂`** over `ℚ`: the isomorphism of algebras given by reading points as
matrices. -/
def smoothFunctionsEquiv :
    smoothFunctions ≃ₐ[ℂ] AdelicPoints.smoothFunctions ℚ (coordinateHopfAlgebra ℚ 2) :=
  adelicSmoothFunctions.comapEquiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2)) (ratInfinitePlacesGLContinuousMulEquiv 2)
    (finiteAdelicPointsGLContinuousMulEquiv ℤ ℚ (𝓞 ℚ) 2)

@[simp]
theorem smoothFunctionsEquiv_apply (Φ : smoothFunctions)
    (g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ 2) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ 2)) :
    (smoothFunctionsEquiv Φ).val g =
      Φ.val (ratInfinitePlacesGLContinuousMulEquiv 2 g.1,
        finiteAdelicPointsGLContinuousMulEquiv ℤ ℚ (𝓞 ℚ) 2 g.2) :=
  adelicSmoothFunctions.comapEquiv_apply _ _ _ _

/-- The inverse of `smoothFunctionsEquiv` reads a pair of matrices as points of `GL₂`. -/
@[simp]
theorem smoothFunctionsEquiv_symm_apply
    (Ψ : AdelicPoints.smoothFunctions ℚ (coordinateHopfAlgebra ℚ 2))
    (p : GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (smoothFunctionsEquiv.symm Ψ).val p =
      Ψ.val ((ratInfinitePlacesGLContinuousMulEquiv 2).symm p.1,
        (finiteAdelicPointsGLContinuousMulEquiv ℤ ℚ (𝓞 ℚ) 2).symm p.2) :=
  adelicSmoothFunctions.comapEquiv_symm_apply _ _ _ _

/-- Reading points as matrices intertwines right translations. -/
theorem smoothFunctionsEquiv_rightTranslate
    (g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ 2) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ 2)) (Φ : smoothFunctions) :
    smoothFunctionsEquiv (adelicSmoothFunctions.rightTranslate 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) _ _
        (ratInfinitePlacesGLContinuousMulEquiv 2 g.1,
          finiteAdelicPointsGLContinuousMulEquiv ℤ ℚ (𝓞 ℚ) 2 g.2) Φ) =
      adelicSmoothFunctions.rightTranslate (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2)) _ _ g
        (smoothFunctionsEquiv Φ) :=
  adelicSmoothFunctions.comapEquiv_rightTranslate _ _ g Φ

/-- Reading points as matrices intertwines right translations by the finite adelic points. -/
theorem smoothFunctionsEquiv_finiteRightTranslate
    (t : FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ 2)) (Φ : smoothFunctions) :
    smoothFunctionsEquiv (adelicSmoothFunctions.finiteRightTranslate
        𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) _ _
        (finiteAdelicPointsGLContinuousMulEquiv ℤ ℚ (𝓞 ℚ) 2 t) Φ) =
      adelicSmoothFunctions.finiteRightTranslate
        (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2)) _ _ t (smoothFunctionsEquiv Φ) :=
  adelicSmoothFunctions.comapEquiv_finiteRightTranslate _ _ t Φ

/-- Reading points as matrices intertwines the actions of the complexified Lie algebras, which are
identified by the differential of `ratInfinitePlacesGLContinuousMulEquiv 2`. -/
theorem smoothFunctionsEquiv_lie
    (X : ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2))
      (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ 2) w)) (Φ : smoothFunctions) :
    smoothFunctionsEquiv ⁅((ratInfinitePlacesGLContinuousMulEquiv 2).groupLieAlgebraLieEquiv
        (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2))
        𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)).baseChange ℂ X, Φ⁆ = ⁅X, smoothFunctionsEquiv Φ⁆ :=
  adelicSmoothFunctions.comapEquiv_lie _ _ X Φ

/-- **Automorphic forms for `GL₂` over `ℚ` in terms of matrices.** A smooth function of finite level
on `GL₂(ℝ) × GL₂(𝔸_f)` is an automorphic form on the algebraic group `GL₂`, for the standard data,
exactly when it is left invariant under `GL₂(ℚ)`, finite under `O(2)` and under the centre of the
enveloping algebra, and of moderate growth for the height on `GL₂(𝔸)`. -/
theorem smoothFunctionsEquiv_mem_automorphicForms_iff {Φ : smoothFunctions} :
    smoothFunctionsEquiv Φ ∈ (AutomorphicData.generalLinear ℚ 2).automorphicForms ↔
      adelicSmoothFunctions.IsAutomorphicForm (ofRat.range.map glEquiv.toMonoidHom)
        (unitarySubgroup (GL (Fin 2) ℝ)) (fun p ↦ height (glEquiv.symm p)) Φ := by
  rw [AutomorphicData.mem_automorphicForms]
  refine adelicSmoothFunctions.isAutomorphicForm_comapEquiv_iff (fun γ ↦ ?_)
    (fun _ ↦ AutomorphicData.mem_compactSubgroupAtInfinity_generalLinear_rat_iff)
    (fun _ ↦ (height_pos _).le) fun g ↦ ?_
  · rw [mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff (R := ℤ), Subgroup.mem_map]
    simp [Prod.ext_iff]
  · refine (height_def _).trans
      (AutomorphicData.height_generalLinear_eq_of_ratEquiv fun i j ↦ ?_).symm
    refine Prod.ext ?_ ?_
    · rw [AdeleRing.ratEquiv_fst, ← glEquiv_fst_apply, MulEquiv.apply_symm_apply]
    · rw [AdeleRing.ratEquiv_snd, ← glEquiv_snd_apply, MulEquiv.apply_symm_apply]

/-! ### Adelic lifts -/

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {Φ : smoothFunctions}

/-- Right translation by the rotation `(cos θ, sin θ; -sin θ, cos θ)` multiplies a smooth adelic
lift of weight `k` by `e^{ikθ}`, if `J` is open and `det J` contains `Ô^×`. -/
theorem IsAdelicLift.rightTranslate_rotation (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (θ : ℝ) :
    adelicSmoothFunctions.rightTranslate 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)
        (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (mapGL ℝ (rotation θ), 1) Φ =
      Complex.exp (k * θ * Complex.I) • Φ := by
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨x, rfl⟩ := glEquiv.surjective p
  have hx := h.rotationType hJ hdet x θ
  rw [map_mul, glEquiv_ofReal, Prod.mul_def] at hx
  rw [adelicSmoothFunctions.rightTranslate_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact hx

/-- **An adelic lift is finite under the maximal compact subgroup `O(2)`**, if `J` is open and
`det J` contains `Ô^×`: it is an eigenvector of the rotations, which have finite index. -/
theorem IsAdelicLift.isGFinite (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) :
    Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))).comp
        ((MonoidHom.inl _ _).comp (unitarySubgroup (GL (Fin 2) ℝ)).subtype)) Φ := by
  have := GeneralLinearGroup.finiteIndex_ker_det_comp_unitarySubgroup_subtype (n := Fin 2) (R := ℝ)
  rw [← Representation.isGFinite_comp_subtype_iff (H := ((GeneralLinearGroup.det (n := Fin 2)
    (R := ℝ)).comp (unitarySubgroup (GL (Fin 2) ℝ)).subtype).ker)]
  refine .of_forall_apply_mem (W := ℂ ∙ Φ) fun g ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨θ, hθ⟩ := exists_mapGL_rotation_eq g.val.property (MonoidHom.mem_ker.1 g.property)
  refine ⟨_, (h.rightTranslate_rotation hJ hdet θ).symm.trans ?_⟩
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.inl_apply, hθ]

/-- **An adelic lift of a holomorphic function is finite under the centre of the enveloping
algebra**, if `J` is open and `det J` contains `Ô^×`: it is an eigenvector of the infinitesimal
rotation, of the Casimir operator and of the scalar matrices. -/
theorem IsAdelicLift.isCenterFinite (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hf : MDiff f) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)) Φ :=
  adelicSmoothFunctions.isCenterFinite_matrix_iff.1 <|
    isCenterFinite_of_gl2Casimir_eq_smul (h.lie_compactCartanH hJ hdet) (h.gl2Casimir_eq hJ hdet hf)
      ((h.lie_one hJ hdet).trans (zero_smul ℂ Φ).symm)

/-- **A smooth adelic lift of a holomorphic function is an automorphic form exactly when the
function is bounded at the cusps.** Let `J` be open with `Ô^× ⊆ det J` and let `η` have open kernel.
An adelic lift, in weight `k`, of level `J` and character `η`, of a holomorphic function `f` is an
automorphic form for `GL₂` over `ℚ` if and only if `f` is bounded, in weight `k`, at every cusp of
the rational intersection `Γ_J = GL₂(ℚ)^+ ∩ J`. -/
theorem IsAdelicLift.smoothFunctionsEquiv_mem_automorphicForms_iff
    (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) :
    smoothFunctionsEquiv Φ ∈ (AutomorphicData.generalLinear ℚ 2).automorphicForms ↔
      ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
        c.IsBoundedAt f k := by
  have hgrowth : HasModerateGrowth (fun p ↦ height (glEquiv.symm p)) Φ.val ↔
      HasModerateGrowth height fun x ↦ Φ.val (glEquiv x) := by
    simpa [Function.comp_def] using (HasModerateGrowth.comp_surjective_iff
      (H := fun p ↦ height (glEquiv.symm p)) (f := Φ.val) glEquiv.surjective).symm
  rw [AdelicGL2.smoothFunctionsEquiv_mem_automorphicForms_iff,
    ← h.hasModerateGrowth_iff hJ hdet hη hf, ← hgrowth]
  exact ⟨fun hΦ ↦ hΦ.growth, fun hΦ ↦
    ⟨h.mem_leftInvariant, h.isGFinite hJ hdet, h.isCenterFinite hJ hdet hf, hΦ⟩⟩

/-! ### Modular forms -/

section Level

variable {N : ℕ} [NeZero N]

/-- **The adelization of a modular form is an automorphic form.** For a modular form `f` of weight
`k` for `Γ₁(N)`, the function `Φ_f` on `GL₂(ℝ) × GL₂(𝔸_f)`, of level `K₁(N)`, is an automorphic form
for `GL₂` over `ℚ`. -/
theorem smoothFunctionsEquiv_smoothAdelize_level1_mem_automorphicForms {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    smoothFunctionsEquiv (smoothAdelize (J := level1 ℚ (Ideal.span {(N : ℤ)})) (η := 1) (k := k)
        (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
        (map_det_level1 ℚ _).ge (by simp)
        (mem_levelFunctions_level1_iff.2 fun _ hδ ↦
          SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hδ))
        (ModularFormClass.holo f).isSmoothOnUpperHalfPlane) ∈
      (AutomorphicData.generalLinear ℚ 2).automorphicForms := by
  have hJ := isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (R := ℤ) (NeZero.ne N))
  rw [(isAdelicLift_smoothAdelize ..).smoothFunctionsEquiv_mem_automorphicForms_iff hJ
      (map_det_level1 ℚ _).ge (by simp) (ModularFormClass.holo f),
    AdelicExamples.GL2.componentGroupReal_level1]
  exact fun c hc ↦ ModularFormClass.bdd_at_cusps f hc

/-- **The adelization of a modular form with nebentypus is an automorphic form.** Let `f` be a
holomorphic function of weight `k` for `Γ₀(N)` with nebentypus `χ` that is bounded at the cusps of
`Γ₀(N)`. Then its adelization, of level `K₀(N)` with the character of `K₀(N)` attached to `χ`, is an
automorphic form for `GL₂` over `ℚ`. -/
theorem smoothFunctionsEquiv_smoothAdelize_level0_mem_automorphicForms {χ : (ZMod N)ˣ →* ℂˣ}
    (hfχ : f ∈ functionCharSpace k χ) (hf : MDiff f)
    (hc : ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) → c.IsBoundedAt f k) :
    smoothFunctionsEquiv (smoothAdelize (η := levelCharacter N χ)
        (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
        (map_det_level0 ℚ _).ge (isOpen_ker_levelCharacter N χ)
        ((levelFunctions_level0 N k χ).ge hfχ) hf.isSmoothOnUpperHalfPlane) ∈
      (AutomorphicData.generalLinear ℚ 2).automorphicForms := by
  have hJ := isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (R := ℤ) (NeZero.ne N))
  rw [(isAdelicLift_smoothAdelize ..).smoothFunctionsEquiv_mem_automorphicForms_iff hJ
      (map_det_level0 ℚ _).ge (isOpen_ker_levelCharacter N χ) hf,
    AdelicExamples.GL2.componentGroupReal_level0]
  exact hc

end Level

end AdelicGL2

end TauCeti
