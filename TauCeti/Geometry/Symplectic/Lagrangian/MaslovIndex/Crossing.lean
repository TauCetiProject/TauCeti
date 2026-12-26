/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.RegularCrossing
public import TauCeti.Geometry.Symplectic.Lagrangian.Crossing
public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.TotallyReal.RealCoord

/-!
# The crossing form formula for the Robbin–Salamon index

Let `(V, ω)` be a finite-dimensional symplectic vector space, `Λ` a path of Lagrangian subspaces
and `L` a Lagrangian subspace. The *crossings* of `Λ` relative to `L` are the times `t ∈ [0, 1]` at
which `Λ t` meets `L`. Robbin and Salamon compute the index `μ(Λ, L)` of the pair formed by `Λ` and
the constant path at `L` from the crossing forms
(`TauCeti.SymplecticForm.lagrangianCrossingForm`): if `Z t : E → V` is a frame of `Λ t`, with
derivative `Z' t` at a crossing `t`, the crossing form is `u ↦ ω (Z t u, Z' t u)` on the vectors
`u` that `Z t` sends into `L`. When every crossing is regular, that is when every crossing form is
nondegenerate,

`μ(Λ, L) = (sign Γ(0) + sign Γ(1)) / 2 + ∑ᶠ t ∈ (0, 1), sign Γ(t)`,

where `sign` is `sigPos - sigNeg` and times that are not crossings contribute zero. This is
`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_lagrangianCrossingForm_add_finsum`.

The proof reads the path in Darboux coordinates `e : V ≃ ℂᵐ` sending `L` onto `ℝᵐ`, which exist
because any two Lagrangian subspaces of symplectic vector spaces of the same dimension are related
by a linear symplectomorphism (`TauCeti.SymplecticForm.exists_isSymplectomorphism_map_eq`). In a
basis of `E` the frame `e ∘ Z t` is `u ↦ X t u + i Y t u` for real matrices `X t` and `Y t`, which
inherit the continuity and the derivatives of `Z`. Its crossing forms are those of `Z`, by
naturality of the crossing form under `e` and under the change of basis. The index is the Maslov
index of any path of unitary frames of the images `e (Λ t)`, so the crossing form formula for
frames that need not be unitary
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_range_complexFrame_le`)
applies.

## Main results

* `TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex_const_eq_lagrangianCrossingForm_add_finsum`
  is the crossing form formula for the index of a path of Lagrangian subspaces relative to a fixed
  Lagrangian subspace, in any frame of the path that is differentiable at its crossings.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 2 (the index of a path with regular crossings relative to a fixed Lagrangian is the sum
  of the signatures of its crossing forms, with half weights at the endpoints).
-/

public section

open Module Set Matrix
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : SymplecticForm V}

/-! ### Frames in Darboux coordinates -/

section Coordinates

variable {m : ℕ} (e : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin m)) (φ : (Fin m → ℝ) ≃ₗ[ℝ] E)

/-- The frame `e ∘ T ∘ φ : ℝᵐ → ℂᵐ` read in coordinates `e` of `V` and `φ` of `E`. -/
private noncomputable def coordFrame (T : E →L[ℝ] V) : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
  (e : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)) ∘ₗ (T : E →ₗ[ℝ] V) ∘ₗ φ.toLinearMap

omit [FiniteDimensional ℝ V] in
/-- The frame in coordinates sends `x` to `e (T (φ x))`. -/
private theorem coordFrame_apply (T : E →L[ℝ] V) (x : Fin m → ℝ) :
    coordFrame e φ T x = e (T (φ x)) :=
  rfl

/-- The entry `(e (T (φ eⱼ)))ᵢ` of the frame in coordinates, a continuous linear functional of
`T`. -/
private noncomputable def coordEntry (i j : Fin m) : (E →L[ℝ] V) →L[ℝ] ℂ :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars ℝ).comp
    ((LinearEquiv.toContinuousLinearEquiv e : V →L[ℝ] EuclideanSpace ℂ (Fin m)).comp
      (ContinuousLinearMap.apply ℝ V (φ (Pi.single j 1))))

/-- The real part `X` of the frame `X + i Y` in coordinates. -/
private noncomputable def coordRe (T : E →L[ℝ] V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (coordEntry e φ i j T).re

/-- The imaginary part `Y` of the frame `X + i Y` in coordinates. -/
private noncomputable def coordIm (T : E →L[ℝ] V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (coordEntry e φ i j T).im

/-- The real and imaginary parts frame the map in coordinates:
`complexFrame X Y = e ∘ T ∘ φ`. -/
private theorem complexFrame_coordRe_coordIm (T : E →L[ℝ] V) :
    complexFrame (coordRe e φ T) (coordIm e φ T) = coordFrame e φ T := by
  refine LinearMap.pi_ext fun j c ↦ PiLp.ext fun i ↦ Complex.ext ?_ ?_ <;>
  · rw [← mul_one c, ← smul_eq_mul, Pi.single_smul', map_smul, map_smul]
    simp [mulVec_single, coordRe, coordIm, coordEntry, coordFrame]

variable {e φ}

/-- The real part of a continuous path of frames is continuous. -/
private theorem continuousOn_coordRe {Z : ℝ → E →L[ℝ] V} {s : Set ℝ} (hZ : ContinuousOn Z s) :
    ContinuousOn (fun r ↦ coordRe e φ (Z r)) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    Complex.continuous_re.comp_continuousOn ((coordEntry e φ i j).continuous.comp_continuousOn hZ)

/-- The imaginary part of a continuous path of frames is continuous. -/
private theorem continuousOn_coordIm {Z : ℝ → E →L[ℝ] V} {s : Set ℝ} (hZ : ContinuousOn Z s) :
    ContinuousOn (fun r ↦ coordIm e φ (Z r)) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    Complex.continuous_im.comp_continuousOn ((coordEntry e φ i j).continuous.comp_continuousOn hZ)

/-- The real and imaginary parts of a path of frames with derivative `Z'` have the entrywise
derivatives the real and imaginary parts of `Z'`. -/
private theorem hasDerivWithinAt_coordRe_coordIm {Z : ℝ → E →L[ℝ] V} {Z' : E →L[ℝ] V}
    {s : Set ℝ} {t : ℝ} (hZ : HasDerivWithinAt Z Z' s t) (i j : Fin m) :
    HasDerivWithinAt (fun r ↦ coordRe e φ (Z r) i j) (coordRe e φ Z' i j) s t ∧
      HasDerivWithinAt (fun r ↦ coordIm e φ (Z r) i j) (coordIm e φ Z' i j) s t :=
  ⟨(Complex.reCLM.comp (coordEntry e φ i j)).hasFDerivAt.comp_hasDerivWithinAt t hZ,
    (Complex.imCLM.comp (coordEntry e φ i j)).hasFDerivAt.comp_hasDerivWithinAt t hZ⟩

/-- **Crossing forms in coordinates.** If `e` carries `ω` to `Im ⟪·, ·⟫` and `L` onto `ℝᵐ`, the
crossing form of the frame `X + i Y = e ∘ T ∘ φ` with velocity `X' + i Y' = e ∘ T' ∘ φ` relative to
`ℝᵐ` is equivalent to the crossing form of `T` with velocity `T'` relative to `L`. -/
private theorem equivalent_lagrangianCrossingForm_complexFrame
    (he : IsSymplectomorphism ω (imInnerSymplecticForm _) e) {L : Submodule ℝ V}
    (hL : (realSubspace (Fin m)).comap (e : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)) = L)
    (T T' : E →L[ℝ] V) :
    ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin m))).lagrangianCrossingForm
      (realSubspace (Fin m)) (complexFrame (coordRe e φ T) (coordIm e φ T))
        (complexFrame (coordRe e φ T') (coordIm e φ T'))).Equivalent
      (ω.lagrangianCrossingForm L (T : E →ₗ[ℝ] V) (T' : E →ₗ[ℝ] V)) := by
  rw [complexFrame_coordRe_coordIm, complexFrame_coordRe_coordIm, ← hL]
  exact ⟨(ω.lagrangianCrossingFormMapIsometryEquiv (isSymplectomorphism_iff.1 he) _ _ _).trans
    (ω.lagrangianCrossingFormCompIsometryEquiv _ _ _ φ)⟩

/-- **Crossings in coordinates.** If `e` carries `L` onto `ℝᵐ` and `T` is injective, a singular
imaginary part `Y` of the frame `X + i Y` of `e ∘ T ∘ φ` is a crossing: the image of `T` meets
`L`. -/
private theorem range_inf_ne_bot_of_det_coordIm_eq_zero {L : Submodule ℝ V}
    (hL : (realSubspace (Fin m)).comap (e : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)) = L)
    {T : E →L[ℝ] V} (hT : Function.Injective T) (h0 : (coordIm e φ T).det = 0) :
    LinearMap.range (T : E →ₗ[ℝ] V) ⊓ L ≠ ⊥ := by
  obtain ⟨v, hv, hYv⟩ := exists_mulVec_eq_zero_iff.2 h0
  -- `e (T (φ v)) = X v + i Y v` is real, so `T (φ v)` is a nonzero vector of `L`.
  have hmem : T (φ v) ∈ L := by
    rw [← hL, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ← coordFrame_apply,
      ← complexFrame_coordRe_coordIm, ← Submodule.mem_comap, comap_complexFrame_realSubspace]
    exact hYv
  refine (Submodule.ne_bot_iff _).2
    ⟨T (φ v), ⟨LinearMap.mem_range_self _ _, hmem⟩, fun h ↦ hv (φ.injective ?_)⟩
  rw [map_zero]
  exact hT (h.trans (map_zero T).symm)

end Coordinates

namespace LagrangianPath

/-- **The crossing form formula for the Robbin–Salamon index.** Let `Λ` be a path of Lagrangian
subspaces of a finite-dimensional symplectic vector space `(V, ω)`, `L` a Lagrangian subspace, and
`Z t : E → V`, for `t ∈ [0, 1]`, injective linear maps with image `Λ t` depending continuously on
`t`. Suppose that at each crossing, a time `t` at which `Λ t` meets `L`, the frame `Z` has a
derivative `Z' t` within `[0, 1]` and the crossing form `u ↦ ω (Z t u, Z' t u)`, on the vectors `u`
that `Z t` sends into `L`, is nondegenerate. Then the index `μ(Λ, L)` of `Λ` relative to the
constant path at `L` is the sum of the signatures of the crossing forms, the crossings at the
endpoints counting one half. Times that are not crossings contribute zero. -/
theorem pairMaslovIndex_const_eq_lagrangianCrossingForm_add_finsum (Λ : ω.LagrangianPath)
    {L : Submodule ℝ V} (hL : ω.IsLagrangian L) {Z Z' : ℝ → E →L[ℝ] V}
    (hZc : ContinuousOn Z (Icc 0 1)) (hinj : ∀ t : I, Function.Injective (Z t))
    (hZ : ∀ t : I, LinearMap.range (Z t : E →ₗ[ℝ] V) = Λ t)
    (hd : ∀ t : I, Λ t ⊓ L ≠ ⊥ → HasDerivWithinAt Z (Z' t) (Icc 0 1) t)
    (hreg : ∀ t : I, Λ t ⊓ L ≠ ⊥ →
      (ω.lagrangianCrossingForm L (Z t : E →ₗ[ℝ] V) (Z' t : E →ₗ[ℝ] V)).Nondegenerate) :
    Λ.pairMaslovIndex (const ω hL) =
      (((sigPos (ω.lagrangianCrossingForm L (Z 0 : E →ₗ[ℝ] V) (Z' 0 : E →ₗ[ℝ] V)) : ℤ) -
          sigNeg (ω.lagrangianCrossingForm L (Z 0 : E →ₗ[ℝ] V) (Z' 0 : E →ₗ[ℝ] V)) +
        ((sigPos (ω.lagrangianCrossingForm L (Z 1 : E →ₗ[ℝ] V) (Z' 1 : E →ₗ[ℝ] V)) : ℤ) -
          sigNeg (ω.lagrangianCrossingForm L (Z 1 : E →ₗ[ℝ] V) (Z' 1 : E →ₗ[ℝ] V))) : ℤ) :
          ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos (ω.lagrangianCrossingForm L (Z t : E →ₗ[ℝ] V) (Z' t : E →ₗ[ℝ] V)) : ℤ) -
          sigNeg (ω.lagrangianCrossingForm L (Z t : E →ₗ[ℝ] V) (Z' t : E →ₗ[ℝ] V))) : ℤ) :
        ℝ) := by
  classical
  -- Darboux coordinates `e : V ≃ ℂᵐ` sending `L` onto `ℝᵐ`.
  set m := finrank ℝ L
  have hV : finrank ℝ V = finrank ℝ (EuclideanSpace ℂ (Fin m)) := by
    rw [← hL.two_mul_finrank, finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨e, he, heL⟩ := exists_isSymplectomorphism_map_eq ω
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m))) hV hL isLagrangian_realSubspace
  have hcomap : (realSubspace (Fin m)).comap (e : V →ₗ[ℝ] EuclideanSpace ℂ (Fin m)) = L := by
    rw [← heL, Submodule.comap_map_eq_of_injective e.injective]
  -- Coordinates `φ : ℝᵐ ≃ E`, since `Z 0` is an isomorphism onto the `m`-dimensional `Λ 0`.
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective (Z 0 : E →ₗ[ℝ] V) (hinj 0)
  have hE : finrank ℝ E = m := by
    have h₀ := (Λ.isLagrangian 0).two_mul_finrank
    have h₁ := hL.two_mul_finrank
    rw [← LinearMap.finrank_range_of_inj (hinj 0), hZ 0]
    omega
  set φ : (Fin m → ℝ) ≃ₗ[ℝ] E := (Module.finBasisOfFinrankEq ℝ E hE).equivFun.symm
  -- The index is the Maslov index of unitary frames of the images `e (Λ t)` relative to `ℝᵐ`.
  obtain ⟨U₀, U₁, γ, hγ⟩ := Λ.exists_path_realImage_eq e he
  have hδ (t : I) : ((Path.refl (1 : unitaryGroup (Fin m) ℂ) t : unitaryGroup (Fin m) ℂ) :
      Matrix (Fin m) (Fin m) ℂ).realImage = (const ω hL t).map (e : V →ₗ[ℝ] _) := by
    rw [Path.refl_apply, const_apply, heL]
    simpa using realImage_map_ofReal (isUnit_one (M := Matrix (Fin m) (Fin m) ℝ))
  -- The crossings of the frame in coordinates are crossings of `Λ`.
  have hcross (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h0 : (coordIm e φ (Z t)).det = 0) :
      Λ ⟨t, ht⟩ ⊓ L ≠ ⊥ :=
    hZ ⟨t, ht⟩ ▸ range_inf_ne_bot_of_det_coordIm_eq_zero hcomap (hinj ⟨t, ht⟩) h0
  rw [Λ.pairMaslovIndex_eq (const ω hL) e he γ (Path.refl 1) hγ hδ,
    UnitaryGroup.pairMaslovIndex_refl_one,
    UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_range_complexFrame_le γ
      (X := fun r ↦ coordRe e φ (Z r)) (Y := fun r ↦ coordIm e φ (Z r))
      (X' := fun r ↦ coordRe e φ (Z' r)) (Y' := fun r ↦ coordIm e φ (Z' r))
      (continuousOn_coordRe hZc) (continuousOn_coordIm hZc) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ht h0 ↦ hasDerivWithinAt_coordRe_coordIm (hd ⟨t, ht⟩ (hcross t ht h0)))
      fun t ht h0 ↦ (equivalent_lagrangianCrossingForm_complexFrame he hcomap _ _).some
        |>.nondegenerate_iff.2 (hreg ⟨t, ht⟩ (hcross t ht h0))]
  · -- The crossing forms in coordinates are those of `Z`.
    simp only [(equivalent_lagrangianCrossingForm_complexFrame he hcomap _ _).sigPos_eq,
      (equivalent_lagrangianCrossingForm_complexFrame he hcomap _ _).sigNeg_eq]
  · intro x y hxy
    rw [complexFrame_coordRe_coordIm, coordFrame_apply, coordFrame_apply] at hxy
    exact φ.injective (hinj t (e.injective hxy))
  · rintro _ ⟨x, rfl⟩
    rw [complexFrame_coordRe_coordIm, coordFrame_apply, hγ t]
    exact Submodule.mem_map_of_mem (hZ t ▸ LinearMap.mem_range_self _ _)

end LagrangianPath

end TauCeti.SymplecticForm
