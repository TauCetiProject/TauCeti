/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Basic
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Examples of arithmetic locally symmetric spaces

* If `G(K_∞)` acts continuously on `E`, then `G(K)` acts on `E` through `G(K) → G(K_∞)`, and
  `[x, a]_U = [y, b]_U` exactly when `y = γ_∞ x` and `b = γ_f a u` for some `γ ∈ G(K)` and `u ∈ U`.
* For the trivial group, `X_U` is the archimedean factor `E`. In particular it is a point when `E`
  is.
* Let `Ô` be the ring of integral finite adeles of `ℚ`. For `GL₁` over `ℚ` at the level
  `GL₁(Ô) = Ô^×`, with a point as archimedean factor, `X_U` is a point.
* For `GL₂` over `ℚ` at the level `GL₂(Ô)`, with the upper half-plane `ℍ` as archimedean factor,
  `X_U` is `GL₂(ℤ)\ℍ`. Here a matrix of negative determinant acts on `ℍ` by
  `z ↦ (a w + b) / (c w + d)`, for `w` the complex conjugate of `z`, so `GL₂(ℤ)\ℍ` is the quotient
  of `SL₂(ℤ)\ℍ` by `z ↦ -w`. The class set `GL₂(ℚ)\GL₂(𝔸_f)/GL₂(Ô)` is a point.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction TauCeti
  TauCeti.AdelicPoints
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)
open scoped UpperHalfPlane

namespace TauCeti.Examples.LocallySymmetricSpace

section General

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-- For a space with a continuous action of `G(K_∞)`, the projection to `X_U` is an open quotient
map, and two classes agree exactly when they differ by a rational point, embedded in `G(K_∞)` and in
`G(𝔸_{K,f})`, and by an element of the level. -/
example {E : Type*} [TopologicalSpace E] [MulAction (InfinitePoints K H) E]
    [ContinuousConstSMul (InfinitePoints K H) E] (U : Subgroup (FiniteAdelicPoints R K H)) :
    letI := MulAction.compHom E (infiniteDiagonal K H)
    IsOpenQuotientMap (fun p : E × FiniteAdelicPoints R K H ↦
        LocallySymmetricSpace.mk U p.1 p.2) ∧
      ∀ (x y : E) (a b : FiniteAdelicPoints R K H),
        LocallySymmetricSpace.mk U x a = LocallySymmetricSpace.mk U y b ↔
          ∃ γ : WithConv (H →ₐ[K] K), ∃ u ∈ U,
            y = infiniteDiagonal K H γ • x ∧ b = finiteDiagonal R K H γ * a * u := by
  let := MulAction.compHom E (infiniteDiagonal K H)
  have : ContinuousConstSMul (WithConv (H →ₐ[K] K)) E :=
    ⟨fun γ ↦ continuous_const_smul (infiniteDiagonal K H γ)⟩
  exact ⟨LocallySymmetricSpace.isOpenQuotientMap_mk E U,
    fun _ _ _ _ ↦ by
      simp only [LocallySymmetricSpace.mk_eq_mk_iff, compHom_smul_def, smul_eq_mul]⟩

/-- **The trivial group**: `x ↦ [x, 1]_U` is a homeomorphism from `E` onto `X_U`. The space is not
the class set, which is a point, unless `E` is a point. -/
example {E : Type*} [TopologicalSpace E] [MulAction (WithConv (K →ₐ[K] K)) E]
    (U : Subgroup (FiniteAdelicPoints R K K)) :
    IsHomeomorph fun x : E ↦ LocallySymmetricSpace.mk U x 1 := by
  have h₁ : ∀ γ : WithConv (K →ₐ[K] K), γ = 1 := fun γ ↦ by ext
  have h₂ : ∀ a : FiniteAdelicPoints R K K, a = 1 := fun a ↦ by ext
  have : Subsingleton (FiniteAdelicPoints R K K) := ⟨fun a b ↦ (h₂ a).trans (h₂ b).symm⟩
  have : ContinuousConstSMul (WithConv (K →ₐ[K] K)) E :=
    ⟨fun γ ↦ by simpa only [h₁ γ, one_smul] using continuous_id'⟩
  refine ⟨LocallySymmetricSpace.continuous_mk continuous_id continuous_const,
    LocallySymmetricSpace.isOpenMap_mk_left (isOpen_discrete _) 1, fun x y h ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨γ, -, hy⟩ := LocallySymmetricSpace.mk_eq_mk_left_iff.1 h
    rw [hy, h₁ γ, one_smul]
  · cases s with | _ x a
    exact ⟨x, by rw [h₂ a]⟩

end General

/-- The level `GLₙ(Ô)` of `GLₙ` over `ℚ`. -/
noncomputable abbrev integralLevel (n : ℕ) :
    Subgroup (FiniteAdelicPoints ℤ ℚ (coordinateHopfAlgebra ℚ n)) :=
  (integralGL ℚ (Fin n) (R := ℤ)).range.comap
    (pointsMulEquiv (R := ℚ) (A := FiniteAdeleRing ℤ ℚ) n :
      FiniteAdelicPoints ℤ ℚ (coordinateHopfAlgebra ℚ n) →* _)

/-- **`GL₁` over `ℚ`**: at the level `Ô^×`, with a point as archimedean factor, the locally
symmetric space `ℚ^×\(pt × 𝔸_f^×/Ô^×)` is a point. -/
example [MulAction (WithConv (coordinateHopfAlgebra ℚ 1 →ₐ[ℚ] ℚ)) PUnit] :
    Subsingleton (LocallySymmetricSpace PUnit (integralLevel 1)) :=
  have : Subsingleton (ClassSet (integralLevel 1)) :=
    (classSetGeneralLinearEquiv ℤ ℚ 1).subsingleton
  LocallySymmetricSpace.subsingleton_of_subsingleton_classSet

/-! ### `GL₂` over `ℚ` -/

/-- The homomorphism `GL₂(ℚ) → GL₂(ℝ)` on the points of the coordinate Hopf algebra. -/
noncomputable def rationalToGLReal :
    WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ) →* GL (Fin 2) ℝ :=
  (GeneralLinearGroup.map (algebraMap ℚ ℝ)).comp (pointsMulEquiv (R := ℚ) (A := ℚ) 2).toMonoidHom

/-- The image of a rational point in `GL₂(ℝ)` is its matrix, with entries mapped to `ℝ`. -/
theorem rationalToGLReal_apply (γ : WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ)) :
    rationalToGLReal γ = GeneralLinearGroup.map (algebraMap ℚ ℝ) (pointsMulEquiv 2 γ) :=
  (rfl)

/-- The rational points of `GL₂` act on `ℍ` through the action of `GL₂(ℝ)`, in which a matrix of
negative determinant acts by `z ↦ (a w + b) / (c w + d)`, for `w` the complex conjugate of `z`. -/
noncomputable abbrev actionUpperHalfPlane :
    MulAction (WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ)) ℍ :=
  MulAction.compHom ℍ rationalToGLReal

attribute [local instance] actionUpperHalfPlane

/-- The images in `GL₂(ℝ)` of the arithmetic group `GL₂(ℚ) ∩ GL₂(Ô)` are the integral
matrices. -/
theorem map_rationalToGLReal_levelArithmetic :
    (levelArithmetic 1 (integralLevel 2)).map rationalToGLReal =
      (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ ℝ)).range := by
  have key (γ : WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ)) :
      γ ∈ levelArithmetic 1 (integralLevel 2) ↔ pointsMulEquiv (R := ℚ) (A := ℚ) 2 γ ∈
        (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ ℚ)).range := by
    rw [levelArithmetic_one, Subgroup.mem_comap, Subgroup.mem_comap, MonoidHom.coe_ofClass,
      pointsMulEquiv_finiteDiagonal, map_algebraMap_mem_range_integralGL_iff]
  have hcomp (g : GL (Fin 2) ℤ) : GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (GeneralLinearGroup.map (algebraMap ℤ ℚ) g) = GeneralLinearGroup.map (algebraMap ℤ ℝ) g := by
    ext
    simp
  ext g
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨g, hg⟩ := (key γ).1 hγ
    exact ⟨g, by rw [rationalToGLReal_apply, ← hg, hcomp]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(pointsMulEquiv 2).symm (GeneralLinearGroup.map (algebraMap ℤ ℚ) g),
      (key _).2 ⟨g, ?_⟩, ?_⟩
    · rw [MulEquiv.apply_symm_apply]
    · rw [rationalToGLReal_apply, MulEquiv.apply_symm_apply, hcomp]

/-- **`GL₂` over `ℚ` at level one**: with archimedean factor `ℍ` and level `GL₂(Ô)`, the locally
symmetric space is `GL₂(ℤ)\ℍ`, through `[z] ↦ [z, 1]`. -/
theorem exists_homeomorph_glTwo_upperHalfPlane :
    ∃ e : orbitRel.Quotient (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ ℝ)).range ℍ ≃ₜ
        LocallySymmetricSpace ℍ (integralLevel 2),
      ∀ z : ℍ, e (Quotient.mk _ z) = LocallySymmetricSpace.mk (integralLevel 2) z 1 := by
  have : ContinuousConstSMul (WithConv (coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] ℚ)) ℍ :=
    ⟨fun γ ↦ continuous_const_smul (rationalToGLReal γ)⟩
  have hU : IsOpen (integralLevel 2 :
      Set (FiniteAdelicPoints ℤ ℚ (coordinateHopfAlgebra ℚ 2))) :=
    (isOpen_range_integralGL ℚ (Fin 2)).preimage
      ((GeneralLinear.pointsContinuousMulEquiv (k := ℚ) 2).continuous.congr
        (GeneralLinear.pointsContinuousMulEquiv_apply 2))
  have : Subsingleton (ClassSet (integralLevel 2)) :=
    (classSetGeneralLinearEquiv ℤ ℚ 2).subsingleton
  -- Both groups act through `GL₂(ℝ)`, where they have the same image.
  have horb (z w : ℍ) :
      orbitRel (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ ℝ)).range ℍ z w ↔
        orbitRel (levelArithmetic 1 (integralLevel 2)) ℍ z w := by
    simp only [← map_rationalToGLReal_levelArithmetic, orbitRel_apply, mem_orbit_iff,
      Subtype.exists, Subgroup.mk_smul, compHom_smul_def, Subgroup.mem_map, exists_prop,
      exists_exists_and_eq_and]
  -- By class number one the piece of the finite adelic point `1` is the whole space.
  refine ⟨(Homeomorph.Quotient.congrRight horb).trans
    (LocallySymmetricSpace.isHomeomorph_fiberMap hU 1).homeomorph, fun z ↦ ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.Quotient.congrRight_mk]
  exact LocallySymmetricSpace.fiberMap_mk 1 z

end TauCeti.Examples.LocallySymmetricSpace
