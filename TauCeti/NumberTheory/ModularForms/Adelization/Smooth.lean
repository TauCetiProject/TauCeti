/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.NumberTheory.ModularForms.Adelization.Basic
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.NumberTheory.ModularForms.UnitarySlash.GroupDerivative
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# The adelization of a smooth function is smooth

Let `J` be an open subgroup of `GL₂(𝔸_f)` over `ℚ` with `Ô^× ⊆ det J`, and let `η` be a character
of `J` with open kernel. If `f` is a smooth function on the upper half-plane, then an adelic lift
`φ` of `f`, viewed as a function on `GL₂(ℝ) × GL₂(𝔸_f)` through `TauCeti.AdelicGL2.glEquiv`, is
smooth of finite level: it is smooth in the real variable, and one open subgroup of `GL₂(𝔸_f)`, the
kernel of `η`, fixes it on the right. It is therefore an element of the algebra
`TauCeti.adelicSmoothFunctions`, on which `𝔤𝔩₂(ℂ)` acts by right differentiation, and it is left
invariant under the diagonal image of `GL₂(ℚ)`.

Every point `(g, t)` can be written with `t = γ_f u`, where `γ ∈ GL₂(ℚ)`, `u ∈ J` and
`det (γ⁻¹ g) > 0`. Near it the function is `x ↦ η(u) (f |ᵤ γ⁻¹ x)(i)`, so smoothness reduces to that
of `g ↦ (f |ᵤ g)(i)` on `GL₂⁺(ℝ)`.

## Main definitions

* `TauCeti.AdelicGL2.smoothFunctions`: the smooth functions of finite level on
  `GL₂(ℝ) × GL₂(𝔸_f)`.
* `TauCeti.AdelicGL2.smoothAdelize`: the adelization of a smooth function, as an element of
  `smoothFunctions`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.comp_glEquiv_symm_mem_smoothFunctions`: an adelic lift of a smooth
  function is smooth of finite level.
* `TauCeti.AdelicGL2.IsAdelicLift.continuous`: an adelic lift of a continuous function is
  continuous.
* `TauCeti.AdelicGL2.IsAdelicLift.isSmoothOnUpperHalfPlane`: conversely, a function with a smooth
  adelic lift is smooth.
* `TauCeti.AdelicGL2.IsAdelicLift.mem_leftInvariant`: it is left `GL₂(ℚ)`-invariant.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField Topology
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator UpperHalfPlane

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti

open TauCeti.UpperHalfPlane

namespace AdelicGL2

/-- The algebra of **smooth functions of finite level** on `GL₂(ℝ) × GL₂(𝔸_f)` over `ℚ`: smooth in
the real variable, and right invariant under one open subgroup of `GL₂(𝔸_f)`. -/
abbrev smoothFunctions :
    Subalgebra ℂ (GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ) → ℂ) :=
  adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)
    (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ}
  {f : ℍ → ℂ} {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- **The local formula for an adelic lift**: at the finite component `γ_f u` and at real matrices
`g` with `det (γ⁻¹ g) > 0`, it is `g ↦ η(u) (f |ᵤ γ⁻¹ g)(i)`. -/
theorem IsAdelicLift.apply_glEquiv_symm (h : IsAdelicLift J η k f φ) (γ : GL (Fin 2) ℚ)
    {g : GL (Fin 2) ℝ}
    (hg : 0 < ((GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ * g).det.val) (u : J) :
    φ (glEquiv.symm (g, GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u)) =
      η u * unitarySlash k ((GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ * g) f
        UpperHalfPlane.I := by
  have hx : glEquiv.symm
      (g, GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u) =
      ofRat γ * ofReal ((GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ * g) * ofFinite u := by
    rw [MulEquiv.symm_apply_eq, glEquiv_ofRat_mul_ofReal_mul_ofFinite, mul_inv_cancel_left]
  rw [hx, h.apply_mul γ hg]

/-- **An adelic lift of a `Cⁿ` function is `Cⁿ` in the real variable.** The cases `n = ∞` and
`n = 0` are smoothness and continuity. -/
theorem IsAdelicLift.contMDiff_glEquiv_symm (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) {n : WithTop ℕ∞}
    (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ UpperHalfPlane.ofComplex) z)
    (t : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ContMDiff 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) n
      fun g : GL (Fin 2) ℝ ↦ φ (glEquiv.symm (g, t)) := by
  intro g₀
  obtain ⟨γ, g, u, hg, hx⟩ :=
    exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet (glEquiv.symm (g₀, t))
  have hx' := congrArg glEquiv hx
  rw [glEquiv_ofRat_mul_ofReal_mul_ofFinite, MulEquiv.apply_symm_apply, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  set M : GL (Fin 2) ℝ := GeneralLinearGroup.map (algebraMap ℚ ℝ) γ
  have h₁ : ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) n
      (fun x : GL (Fin 2) ℝ ↦ unitarySlash k x f UpperHalfPlane.I) (M⁻¹ * (M * g)) := by
    rw [inv_mul_cancel_left]
    exact contMDiffAt_unitarySlash_apply_I k (hf _) hg
  have h₂ : ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) n
      (fun x : GL (Fin 2) ℝ ↦ M⁻¹ * x) (M * g) := contMDiffAt_mul_left
  have h₃ : ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) n
      (fun x : GL (Fin 2) ℝ ↦ (η u : ℂ) * unitarySlash k (M⁻¹ * x) f UpperHalfPlane.I) (M * g) :=
    contMDiffAt_const.mul (ContMDiffAt.comp (M * g) h₁ h₂)
  refine h₃.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ x : GL (Fin 2) ℝ in 𝓝 (M * g), M⁻¹ * x ∈ GLPos (Fin 2) ℝ := by
    have hlim : Filter.Tendsto (fun x : GL (Fin 2) ℝ ↦ M⁻¹ * x) (𝓝 (M * g)) (𝓝 g) := by
      simpa only [inv_mul_cancel_left] using (continuous_const_mul M⁻¹).tendsto (M * g)
    exact hlim.eventually (GLPos.isOpen.mem_nhds ((mem_glpos g).mpr hg))
  filter_upwards [hpos] with x hx
  exact h.apply_glEquiv_symm γ ((mem_glpos _).mp hx) u

/-- The subgroup `ker η` of `GL₂(𝔸_f)` fixes an adelic lift on the right. -/
private theorem IsAdelicLift.apply_glEquiv_symm_mul (h : IsAdelicLift J η k f φ)
    {v : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hv : v ∈ η.ker.map J.subtype) (x : GL (Fin 2) ℝ)
    (t : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    φ (glEquiv.symm (x, t * v)) = φ (glEquiv.symm (x, t)) := by
  obtain ⟨u, hu, hv⟩ := Subgroup.mem_map.mp hv
  have hxu : glEquiv.symm (x, t * v) = glEquiv.symm (x, t) * ofFinite u := by
    rw [MulEquiv.symm_apply_eq, map_mul, MulEquiv.apply_symm_apply, glEquiv_ofFinite,
      Prod.mk_mul_mk, mul_one, ← hv, Subgroup.subtype_apply]
  rw [hxu, h.mul_ofFinite, MonoidHom.mem_ker.mp hu, Units.val_one, one_mul]

/-- If `J` is open in `GL₂(𝔸_f)` and the kernel of the character `η` of `J` is open in `J`, then the
kernel of `η` is an open subgroup of `GL₂(𝔸_f)`. -/
theorem isOpen_map_subtype_ker
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J)) :
    IsOpen (η.ker.map J.subtype : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
  rw [Subgroup.coe_map]
  exact hJ.isOpenMap_subtypeVal _ hη

/-- **An adelic lift of a smooth function is smooth of finite level**, if `J` is open, `det J`
contains the everywhere-integral units and the kernel of `η` is open. The kernel of `η` fixes the
lift on the right. -/
theorem IsAdelicLift.comp_glEquiv_symm_mem_smoothFunctions (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : IsSmoothOnUpperHalfPlane f) :
    (fun p ↦ φ (glEquiv.symm p)) ∈ smoothFunctions :=
  adelicSmoothFunctions.mem_iff.mpr ⟨⟨η.ker.map J.subtype, isOpen_map_subtype_ker hJ hη⟩,
    adelicSmoothFunctions.mem_level_iff.mpr
      ⟨fun t ↦ h.contMDiff_glEquiv_symm hJ hdet (hf.contDiffAt ⊤) t, fun x _ hv ↦
        mem_rightTranslationStabilizer.mpr fun t ↦ h.apply_glEquiv_symm_mul hv x t⟩⟩

/-- An adelic lift of a continuous function is continuous on `GL₂(𝔸)`, if `J` is open, `det J`
contains the everywhere-integral units and the kernel of `η` is open. -/
theorem IsAdelicLift.continuous (h : IsAdelicLift J η k f φ)
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : Continuous f) : Continuous φ := by
  have hf₀ (z : ℍ) : ContDiffAt ℝ 0 (f ∘ UpperHalfPlane.ofComplex) z :=
    contDiffAt_zero.mpr ⟨_, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
      hf.comp_continuousOn fun _ hw ↦
        (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hw).continuousAt.continuousWithinAt⟩
  suffices H : Continuous fun p ↦ φ (glEquiv.symm p) by
    simpa only [Function.comp_def, MulEquiv.symm_apply_apply] using H.comp continuous_glEquiv
  -- The lift is continuous in the real variable and locally constant in the finite one.
  have hloc : IsLocallyConstant fun t ↦ fun x ↦ φ (glEquiv.symm (x, t)) :=
    isLocallyConstant_of_le_rightTranslationStabilizer (isOpen_map_subtype_ker hJ hη) fun _ hv ↦
      mem_rightTranslationStabilizer.mpr fun t ↦ funext fun x ↦ h.apply_glEquiv_symm_mul hv x t
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  refine ((h.contMDiff_glEquiv_symm hJ hdet hf₀ p.2).continuous.comp
    continuous_fst).continuousAt.congr ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (hloc.eventually_eq p.2)] with q hq
  exact congrFun hq.symm q.1

/-- **A function with a smooth adelic lift is smooth**: if a smooth function of finite level is an
adelic lift of `f`, then `f` is smooth on the upper half-plane. -/
theorem IsAdelicLift.isSmoothOnUpperHalfPlane {Φ : smoothFunctions}
    (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x)) : IsSmoothOnUpperHalfPlane f := by
  refine (isSmoothOnUpperHalfPlane_iff_contMDiffAt_unitarySlash k).mpr fun g hg ↦ ?_
  refine (adelicSmoothFunctions.contMDiff_slice Φ 1).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [GLPos.isOpen.mem_nhds ((mem_glpos g).mpr hg)] with x hx
  rw [← h.apply_ofReal_eq_unitarySlash ((mem_glpos x).mp hx), glEquiv_ofReal]

/-- Two smooth functions of finite level that restrict to adelic lifts of the same function agree,
if `J` is open and `det J` contains the everywhere-integral units. -/
theorem smoothFunctions_eq_of_isAdelicLift
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) {Φ Φ' : smoothFunctions}
    (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (h' : IsAdelicLift J η k f fun x ↦ Φ'.val (glEquiv x)) : Φ = Φ' := by
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨x, rfl⟩ := glEquiv.surjective p
  exact congrFun (h.unique hJ hdet h') x

/-- **Left invariance**: an adelic lift, viewed on `GL₂(ℝ) × GL₂(𝔸_f)`, is left invariant under the
diagonal image of `GL₂(ℚ)`. -/
theorem IsAdelicLift.mem_leftInvariant {Φ : smoothFunctions}
    (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x)) :
    Φ ∈ adelicSmoothFunctions.leftInvariant 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (ofRat.range.map glEquiv.toMonoidHom) := by
  rw [adelicSmoothFunctions.mem_leftInvariant_iff]
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩ p
  obtain ⟨x, rfl⟩ := glEquiv.surjective p
  rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul]
  exact h.ofRat_mul γ x

/-- **The adelization of a smooth function**, as a smooth function of finite level on
`GL₂(ℝ) × GL₂(𝔸_f)`. -/
def smoothAdelize (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : f ∈ levelFunctions J η k) (hs : IsSmoothOnUpperHalfPlane f) : smoothFunctions :=
  ⟨fun p ↦ adelize J η k f (glEquiv.symm p),
    (adelize_isAdelicLift hf).comp_glEquiv_symm_mem_smoothFunctions hJ hdet hη hs⟩

section SmoothAdelize

variable (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
  (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
  (hf : f ∈ levelFunctions J η k) (hs : IsSmoothOnUpperHalfPlane f)

/-- The values of the smooth adelization are those of the adelization. -/
theorem smoothAdelize_apply (p : GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (smoothAdelize hJ hdet hη hf hs).val p = adelize J η k f (glEquiv.symm p) :=
  (rfl)

/-- The smooth adelization at the components of an element of `GL₂(𝔸)`. -/
@[simp]
theorem smoothAdelize_apply_glEquiv (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    (smoothAdelize hJ hdet hη hf hs).val (glEquiv x) = adelize J η k f x := by
  rw [smoothAdelize_apply, MulEquiv.symm_apply_apply]

/-- The smooth adelization of `f` is an adelic lift of `f`. -/
theorem isAdelicLift_smoothAdelize :
    IsAdelicLift J η k f fun x ↦ (smoothAdelize hJ hdet hη hf hs).val (glEquiv x) := by
  simp only [smoothAdelize_apply_glEquiv]
  exact adelize_isAdelicLift hf

end SmoothAdelize

end AdelicGL2

end TauCeti
