/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.ModularForms.Adelization.Growth
public import TauCeti.NumberTheory.ModularForms.Adelization.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear.Rat
public import TauCeti.RepresentationTheory.Automorphic.Form.Comap
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.NumberTheory.ModularForms.Adelization.DifferentialEquations
import TauCeti.NumberTheory.ModularForms.Adelization.Inverse
import TauCeti.RepresentationTheory.GL2.CompactCartan.CenterFinite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The adelization of a modular form is an automorphic form for `GL₂`

Automorphic forms on a reductive group over a number field are functions on the adelic points of the
group, described by its coordinate Hopf algebra. The adelization of a modular form is a function on
the matrices in `GL₂(ℝ) × GL₂(𝔸_f)`. This file identifies the two settings for `GL₂` over `ℚ`, and
proves that the adelization of a modular form is an automorphic form, for the standard data: the
maximal compact subgroup `O(2)` at infinity and the height of the adelic matrix.

Let `f` be a holomorphic function on the upper half-plane with a smooth adelic lift `Φ` in weight
`k`, of level `J` and character `η`. Each of the conditions on `Φ` comes from a property of `f`:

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
  holomorphic.
* `TauCeti.AdelicGL2.IsAdelicLift.smoothFunctionsEquiv_mem_automorphicForms_iff`: a smooth adelic
  lift of a holomorphic function is an automorphic form exactly when the function is bounded at the
  cusps.
* `TauCeti.AdelicGL2.exists_mem_automorphicForms_of_modularForm_Gamma1`: the adelization of a
  modular form for `Γ₁(N)` is an automorphic form.
* `TauCeti.AdelicGL2.exists_mem_automorphicForms_of_mem_functionCharSpace`: the adelization at level
  `Γ₀(N)` of a modular form with nebentypus is an automorphic form.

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
attribute [local instance high] InfinitePlace.Completion.algebraSelf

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
    (infinitePointsModel ℚ (coordinateHopfAlgebra ℚ 2)) (ratInfinitePlacesGLEquiv 2)
    (finiteAdelicPointsGLEquiv ℤ ℚ (𝓞 ℚ) 2)

@[simp]
theorem smoothFunctionsEquiv_apply (Φ : smoothFunctions)
    (g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ 2) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ 2)) :
    (smoothFunctionsEquiv Φ).val g =
      Φ.val (ratInfinitePlacesGLEquiv 2 g.1, finiteAdelicPointsGLEquiv ℤ ℚ (𝓞 ℚ) 2 g.2) :=
  adelicSmoothFunctions.comapEquiv_apply _ _ _ _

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
    (fun _ ↦ mem_compactSubgroupAtInfinity_generalLinear_rat_iff)
    (fun _ ↦ (height_pos _).le) fun g ↦ ?_
  · rw [mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff (R := ℤ), Subgroup.mem_map]
    simp [Prod.ext_iff]
  · refine (height_def _).trans (height_generalLinear_eq_of_ratEquiv fun i j ↦ ?_).symm
    refine Prod.ext ?_ ?_
    · rw [AdeleRing.ratEquiv_fst, ← glEquiv_fst_apply, MulEquiv.apply_symm_apply]
    · rw [AdeleRing.ratEquiv_snd, ← glEquiv_snd_apply, MulEquiv.apply_symm_apply]

/-! ### Adelic lifts -/

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {Φ : smoothFunctions}

/-- Right translation by the rotation `(cos θ, sin θ; -sin θ, cos θ)` multiplies a smooth adelic
lift of weight `k` by `e^{ikθ}`. -/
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

/-- An element of `O(2)` of determinant one is a rotation. -/
private theorem exists_mapGL_rotation_eq {g : GL (Fin 2) ℝ}
    (hg : g ∈ unitarySubgroup (GL (Fin 2) ℝ)) (hdet : GeneralLinearGroup.det g = 1) :
    ∃ θ : ℝ, mapGL ℝ (rotation θ) = g := by
  have hdet' : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  obtain ⟨z, -, hz⟩ := exists_circleRotation_eq
    (g := ⟨g, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg⟩) hdet'
  refine ⟨Complex.arg z, Units.ext ?_⟩
  have := congrArg Subtype.val hz
  rw [circleRotation_apply, coe_orthogonalRotation] at this
  simpa [mapGL_coe_matrix] using this

/-- The rotations have finite index in `O(2)`. -/
private theorem finiteIndex_ker_det_unitarySubgroup :
    ((GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).comp
      (unitarySubgroup (GL (Fin 2) ℝ)).subtype).ker.FiniteIndex := by
  have hfin : Finite ((GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).comp
      (unitarySubgroup (GL (Fin 2) ℝ)).subtype).range := by
    refine Set.Finite.subset (Set.toFinite {1, -1}) ?_
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    have h := (mem_unitaryGroup_iff.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg))
    have h' := congrArg Matrix.det h
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial, det_one] at h'
    exact (mul_self_eq_one_iff.1 h').imp (fun h ↦ Units.ext h) fun h ↦ Units.ext h
  infer_instance

/-- **An adelic lift is finite under the maximal compact subgroup `O(2)`**: it is an eigenvector of
the rotations, which have finite index. -/
theorem IsAdelicLift.isGFinite (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) :
    Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))).comp
        ((MonoidHom.inl _ _).comp (unitarySubgroup (GL (Fin 2) ℝ)).subtype)) Φ := by
  have := finiteIndex_ker_det_unitarySubgroup
  rw [← Representation.isGFinite_comp_subtype_iff (H := ((GeneralLinearGroup.det (n := Fin 2)
    (R := ℝ)).comp (unitarySubgroup (GL (Fin 2) ℝ)).subtype).ker)]
  refine .of_forall_apply_mem (W := ℂ ∙ Φ) fun g ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨θ, hθ⟩ := exists_mapGL_rotation_eq g.val.property (MonoidHom.mem_ker.1 g.property)
  refine ⟨_, (h.rightTranslate_rotation hJ hdet θ).symm.trans ?_⟩
  rw [hθ]
  rfl

/-- **An adelic lift of a holomorphic function is finite under the centre of the enveloping
algebra**: it is an eigenvector of the infinitesimal rotation, of the Casimir operator and of the
scalar matrices. -/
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
theorem exists_mem_automorphicForms_of_modularForm_Gamma1 {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    ∃ Φ : smoothFunctions,
      (∀ x, Φ.val (glEquiv x) = adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f x) ∧
        smoothFunctionsEquiv Φ ∈ (AutomorphicData.generalLinear ℚ 2).automorphicForms := by
  have hJ := isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (R := ℤ) (NeZero.ne N))
  have hdet := (map_det_level1 ℚ (Ideal.span {(N : ℤ)})).ge
  have hη : IsOpen ((1 : level1 ℚ (Ideal.span {(N : ℤ)}) →* ℂˣ).ker :
      Set (level1 ℚ (Ideal.span {(N : ℤ)}))) := by
    simp
  have hf : MDiff (f : ℍ → ℂ) := ModularFormClass.holo f
  let Φ := smoothAdelize hJ hdet hη (k := k) (f := f)
    (mem_levelFunctions_level1_iff.2 fun _ hδ ↦
      SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hδ))
    hf.isSmoothOnUpperHalfPlane
  have hΦ : IsAdelicLift _ 1 k f fun x ↦ Φ.val (glEquiv x) := isAdelicLift_smoothAdelize ..
  refine ⟨Φ, fun x ↦ smoothAdelize_apply_glEquiv .., ?_⟩
  rw [hΦ.smoothFunctionsEquiv_mem_automorphicForms_iff hJ hdet hη hf,
    ← hΦ.hasModerateGrowth_iff hJ hdet hη hf, hΦ.hasModerateGrowth_level1_iff hf]
  exact fun c hc ↦ ModularFormClass.bdd_at_cusps f hc

/-- **The adelization of a modular form with nebentypus is an automorphic form.** Let `f` be a
holomorphic function of weight `k` for `Γ₀(N)` with nebentypus `χ` that is bounded at the cusps of
`Γ₀(N)`. Then its adelization, of level `K₀(N)` with the character of `K₀(N)` attached to `χ`, is an
automorphic form for `GL₂` over `ℚ`. -/
theorem exists_mem_automorphicForms_of_mem_functionCharSpace {χ : (ZMod N)ˣ →* ℂˣ}
    (hfχ : f ∈ functionCharSpace k χ) (hf : MDiff f)
    (hc : ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) → c.IsBoundedAt f k) :
    ∃ Φ : smoothFunctions,
      (∀ x, Φ.val (glEquiv x) =
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f x) ∧
        smoothFunctionsEquiv Φ ∈ (AutomorphicData.generalLinear ℚ 2).automorphicForms := by
  have hJ := isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (R := ℤ) (NeZero.ne N))
  have hdet := (map_det_level0 ℚ (Ideal.span {(N : ℤ)})).ge
  have hη := isOpen_ker_levelCharacter N χ
  let Φ := smoothAdelize hJ hdet hη (levelFunctions_level0 N k χ ▸ hfχ) hf.isSmoothOnUpperHalfPlane
  have hΦ : IsAdelicLift _ (levelCharacter N χ) k f fun x ↦ Φ.val (glEquiv x) :=
    isAdelicLift_smoothAdelize ..
  refine ⟨Φ, fun x ↦ smoothAdelize_apply_glEquiv .., ?_⟩
  rw [hΦ.smoothFunctionsEquiv_mem_automorphicForms_iff hJ hdet hη hf,
    ← hΦ.hasModerateGrowth_iff hJ hdet hη hf, hΦ.hasModerateGrowth_level0_iff hf]
  exact hc

end Level

end AdelicGL2

end TauCeti
