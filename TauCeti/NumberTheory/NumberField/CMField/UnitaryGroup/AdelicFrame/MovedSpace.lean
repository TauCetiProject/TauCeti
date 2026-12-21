/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors

/-!
# Frame coordinates and rational vectors of a moved space

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`) and `g ∈ G(s)`. The moved space `V · g = (J, x g)` has frame
`x g`, so the adelic vector with frame coordinates `w` in `V · g` is `(x g)⁻¹ w = g⁻¹ (x⁻¹ w)`
(`TauCeti.FramedHermitianSpace.frameCoords_smul_symm_apply`), and its rational vectors are
`g⁻¹ • Λ_V` (`TauCeti.FramedHermitianSpace.rationalVectors_smul`).

An element `g ∈ G(s)` carrying `Λ_V` into `Λ_W` conjugates the frames by a rational isometry
`a ∈ GL_ι(E)` with `a* J_W a = J_V`, so `g⁻¹` carries `Λ_W` into `Λ_V`
(`TauCeti.FramedHermitianSpace.mapsTo_rationalVectors_inv`), the stabilizer of `Λ_V` in `G(s)` is
exactly `Γ_V` (`TauCeti.FramedHermitianSpace.mem_rationalPoints_iff_mapsTo_rationalVectors`), and
any two elements carrying `Λ_V` into `Λ_W` differ on the left by an element of `Γ_W`
(`TauCeti.FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors`). Conversely,
any rational isometry `a* J_W a = J_V` produces `g ∈ G(s)` carrying `Λ_V` into `Λ_W`
(`TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq`).

## Main results

* `TauCeti.FramedHermitianSpace.frameCoords_smul_symm_apply`: the coordinates of the moved space
  `V · g` are `g⁻¹ x⁻¹`.
* `TauCeti.FramedHermitianSpace.rationalVectors_smul`: the rational vectors of `V · g` are
  `g⁻¹ • Λ_V`.
* `TauCeti.FramedHermitianSpace.smul_rationalVectors_of_frame_mul`: if `x_W g x_V⁻¹ = a` for a
  rational `a ∈ GL_ι(E)`, then `g • V.rationalVectors γ = W.rationalVectors (a *ᵥ γ)`.
* `TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq`: a rational
  isometry `a* J_W a = J_V` produces `g ∈ G(s)` carrying `Λ_V` into `Λ_W`.
* `TauCeti.FramedHermitianSpace.exists_isometry_of_mapsTo_rationalVectors`: if `g ∈ G(s)` carries
  `Λ_V` into `Λ_W`, then `W.frame * g * V.frame⁻¹` is the diagonal image of a rational isometry
  `a ∈ GL_ι(E)` with `a* J_W a = J_V`.
* `TauCeti.FramedHermitianSpace.mapsTo_rationalVectors_inv`: if `g` carries `Λ_V` into `Λ_W`, then
  `g⁻¹` carries `Λ_W` into `Λ_V`.
* `TauCeti.FramedHermitianSpace.mem_rationalPoints_iff_mapsTo_rationalVectors`: `g ∈ Γ_V` if and
  only if `g` carries `Λ_V` into `Λ_V`.
* `TauCeti.FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors`: two elements
  carrying `Λ_V` into `Λ_W` differ on the left by an element of `Γ_W`.

## Provenance

Adapted from `New.Space.rho_omega` in `src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` and
`New.Space.exists_mapsTo_ratVectors` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates of the moved space `V · g = (J, x g)` are `g⁻¹ x⁻¹`. As a `simp` lemma it
fires before the matrix expansion `frameCoords_symm_apply`. -/
@[simp high]
theorem frameCoords_smul_symm_apply (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (w : ι → 𝔸[E]) :
    (g • V).frameCoords.symm w = g.unop⁻¹ • V.frameCoords.symm w := by
  rw [frameCoords_symm_apply, frameCoords_symm_apply, adelicUnitaryGroup.smul_def, frame_smul]
  simp [Subgroup.smul_def, Units.smul_def, mulVec_mulVec, _root_.mul_inv_rev]

/-- The rational vectors of the moved space `V · g` are `g⁻¹ • Λ_V`. -/
@[simp]
theorem rationalVectors_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (γ : ι → E) :
    (g • V).rationalVectors γ = g.unop⁻¹ • V.rationalVectors γ := by
  rw [rationalVectors_eq_frameCoords_symm, rationalVectors_eq_frameCoords_symm,
    frameCoords_smul_symm_apply]

/-- If `g ∈ G(s)` conjugates the frame of `V` to that of `W` by a rational matrix `a ∈ GL_ι(E)`,
then `g` acts on `Λ_V` by `g • V.rationalVectors γ = W.rationalVectors (a *ᵥ γ)`. -/
theorem smul_rationalVectors_of_frame_mul {V W : FramedHermitianSpace E s}
    {g : adelicUnitaryGroup E s} {a : GL ι E}
    (hg₁ : W.frame.1 * g.val.1 * V.frame.1⁻¹ =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a)
    (hg₂ : W.frame.2 * g.val.2 * V.frame.2⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a)
    (γ : ι → E) :
    g • V.rationalVectors γ = W.rationalVectors ((a : Matrix ι ι E) *ᵥ γ) := by
  have hf₁ : g.val.1 * V.frame.1⁻¹ =
      W.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a := by
    have h := congrArg (W.frame.1⁻¹ * ·) hg₁
    simpa only [mul_assoc, inv_mul_cancel_left] using h
  have hf₂ : g.val.2 * V.frame.2⁻¹ =
      W.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a := by
    have h := congrArg (W.frame.2⁻¹ * ·) hg₂
    simpa only [mul_assoc, inv_mul_cancel_left] using h
  rw [adelicUnitaryGroup.smul_def, rationalVectors_apply, rationalVectors_apply]
  refine Prod.ext ?_ ?_
  · simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnitaryGroup.coe_infinitePart, mulVec_mulVec]
    rw [← Units.val_mul, hf₁, Units.val_mul, ← mulVec_mulVec]
    have hcoe : (↑(GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a) :
        Matrix ι ι (InfiniteAdeleRing E)) =
        (a : Matrix ι ι E).map (algebraMap E (InfiniteAdeleRing E)) := rfl
    have hvec : algebraMap E (InfiniteAdeleRing E) ∘ ((a : Matrix ι ι E) *ᵥ γ) =
        (a : Matrix ι ι E).map (algebraMap E (InfiniteAdeleRing E)) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ γ) :=
      funext fun i ↦ RingHom.map_mulVec _ _ _ i
    rw [hcoe, hvec]
  · simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnitaryGroup.coe_finitePart, mulVec_mulVec]
    rw [← Units.val_mul, hf₂, Units.val_mul, ← mulVec_mulVec]
    have hcoe : (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) : Matrix ι ι 𝔸ᶠ[E]) =
        (a : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E]) := rfl
    have hvec : algebraMap E 𝔸ᶠ[E] ∘ ((a : Matrix ι ι E) *ᵥ γ) =
        (a : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ γ) :=
      funext fun i ↦ RingHom.map_mulVec _ _ _ i
    rw [hcoe, hvec]

/-- A rational isometry `a* J_W a = J_V` gives an element `g ∈ G(s)` carrying `Λ_V` into `Λ_W`. -/
theorem exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq {V W : FramedHermitianSpace E s}
    {a : GL ι E} (ha : star (a : Matrix ι ι E) * W.gram * a = V.gram) :
    ∃ g : adelicUnitaryGroup E s,
      Set.MapsTo (g • ·) (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        W.rationalVectors.range := by
  -- Step 1: transport `a* J_W a = J_V` to the infinite and finite adele rings.
  let a₁ : GL ι (InfiniteAdeleRing E) :=
    GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a
  let a₂ : GL ι 𝔸ᶠ[E] := GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a
  have ha₁_coe : (a₁ : Matrix ι ι (InfiniteAdeleRing E)) =
      (a : Matrix ι ι E).map (algebraMap E (InfiniteAdeleRing E)) := rfl
  have ha₂_coe : (a₂ : Matrix ι ι 𝔸ᶠ[E]) = (a : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E]) := rfl
  have ha₁ : star (a₁ : Matrix ι ι (InfiniteAdeleRing E)) *
      W.gram.map (algebraMap E _) * (a₁ : Matrix ι ι _) = V.gram.map (algebraMap E _) := by
    have hstar : star (a₁ : Matrix ι ι (InfiniteAdeleRing E)) =
        (star (a : Matrix ι ι E)).map (algebraMap E (InfiniteAdeleRing E)) := by
      ext i j : 1
      simp [ha₁_coe, Matrix.star_apply]
    rw [hstar, ha₁_coe, ← Matrix.map_mul, ← Matrix.map_mul, ha]
  have ha₂ : star (a₂ : Matrix ι ι 𝔸ᶠ[E]) * W.gram.map (algebraMap E _) * (a₂ : Matrix ι ι _) =
      V.gram.map (algebraMap E _) := by
    have hstar : star (a₂ : Matrix ι ι 𝔸ᶠ[E]) =
        (star (a : Matrix ι ι E)).map (algebraMap E 𝔸ᶠ[E]) := by
      ext i j : 1
      simp [ha₂_coe, Matrix.star_apply]
    rw [hstar, ha₂_coe, ← Matrix.map_mul, ← Matrix.map_mul, ha]
  -- Step 2: check that `x_W⁻¹ a x_V` lies in `G(s)` at the infinite and finite places.
  have hg₁ : W.frame.1⁻¹ * a₁ * V.frame.1 ∈
      unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    rw [mem_unitaryGroupOf_iff]
    calc
      star (↑(W.frame.1⁻¹ * a₁ * V.frame.1) : Matrix ι ι (InfiniteAdeleRing E)) *
          diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
          ↑(W.frame.1⁻¹ * a₁ * V.frame.1)
        = star (V.frame.1 : Matrix ι ι _) * (star (a₁ : Matrix ι ι _) *
            (star (↑W.frame.1⁻¹ : Matrix ι ι _) *
              diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
              (↑W.frame.1⁻¹ : Matrix ι ι _)) * (a₁ : Matrix ι ι _)) *
            (V.frame.1 : Matrix ι ι _) := by
          simp only [Units.val_mul, star_mul, Matrix.mul_assoc]
      _ = star (V.frame.1 : Matrix ι ι _) * (star (a₁ : Matrix ι ι _) *
            W.gram.map (algebraMap E _) * (a₁ : Matrix ι ι _)) *
            (V.frame.1 : Matrix ι ι _) := by
          rw [W.star_inv_frame_fst_mul_diagonal]
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
          rw [ha₁, V.star_mul_gram_mul_fst]
  have hg₂ : W.frame.2⁻¹ * a₂ * V.frame.2 ∈ unitaryGroupOf (1 : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [mem_unitaryGroupOf_iff, Matrix.mul_one]
    calc
      star (↑(W.frame.2⁻¹ * a₂ * V.frame.2) : Matrix ι ι 𝔸ᶠ[E]) *
          ↑(W.frame.2⁻¹ * a₂ * V.frame.2)
        = star (V.frame.2 : Matrix ι ι _) * (star (a₂ : Matrix ι ι _) *
            (star (↑W.frame.2⁻¹ : Matrix ι ι _) * (↑W.frame.2⁻¹ : Matrix ι ι _)) *
            (a₂ : Matrix ι ι _)) * (V.frame.2 : Matrix ι ι _) := by
          simp only [Units.val_mul, star_mul, Matrix.mul_assoc]
      _ = star (V.frame.2 : Matrix ι ι _) * (star (a₂ : Matrix ι ι _) *
            W.gram.map (algebraMap E _) * (a₂ : Matrix ι ι _)) *
            (V.frame.2 : Matrix ι ι _) := by
          rw [W.star_inv_frame_snd]
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = 1 := by
          rw [ha₂, V.star_mul_gram_mul_snd]
  -- Step 3: verify `g • (x_V⁻¹ γ) = x_W⁻¹ (a γ)` for all `γ ∈ E^ι`.
  let g : adelicUnitaryGroup E s :=
    ⟨(W.frame.1⁻¹ * a₁ * V.frame.1, W.frame.2⁻¹ * a₂ * V.frame.2), hg₁, unitaryGroupOf_one.le hg₂⟩
  refine ⟨g, ?_⟩
  rintro _ ⟨γ, rfl⟩
  refine ⟨(a : Matrix ι ι E) *ᵥ γ, ?_⟩
  exact (smul_rationalVectors_of_frame_mul (V := V) (W := W) (g := g) (a := a)
    (by simp [g, a₁, mul_assoc]) (by simp [g, a₂, mul_assoc]) γ).symm

/-- If `g ∈ G(s)` carries `Λ_V` into `Λ_W`, then `W.frame * g * V.frame⁻¹` is the diagonal image
of a rational isometry `a ∈ GL_ι(E)` with `a* J_W a = J_V`. -/
theorem exists_isometry_of_mapsTo_rationalVectors {V W : FramedHermitianSpace E s}
    {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) :
    ∃ a : GL ι E, star (a : Matrix ι ι E) * W.gram * a = V.gram ∧
      W.frame.1 * g.val.1 * V.frame.1⁻¹ =
        GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a ∧
      W.frame.2 * g.val.2 * V.frame.2⁻¹ =
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a := by
  -- Step 1: read the columns of `x_W g x_V⁻¹` off the images of the standard basis vectors.
  have hcol (j : ι) : ∃ γ : ι → E, W.rationalVectors γ = g • V.rationalVectors (Pi.single j 1) :=
    hg ⟨Pi.single j 1, rfl⟩
  choose col hcol using hcol
  let M : Matrix ι ι E := Matrix.of fun i j ↦ col j i
  have hM₁ : (↑(W.frame.1 * g.val.1 * V.frame.1⁻¹) : Matrix ι ι (InfiniteAdeleRing E)) =
      M.map (algebraMap E (InfiniteAdeleRing E)) := by
    ext i j
    have h1 := congrArg (fun p ↦ ((W.frame.1 : Matrix ι ι _) *ᵥ p.1) i) (hcol j).symm
    rw [adelicUnitaryGroup.smul_def, rationalVectors_apply, rationalVectors_apply] at h1
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnitaryGroup.coe_infinitePart, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mulVec] at h1
    have hsingle : (algebraMap E (InfiniteAdeleRing E) ∘ Pi.single j (1 : E)) =
        Pi.single j (1 : InfiniteAdeleRing E) := by
      ext k
      simp [Pi.single_apply, apply_ite (algebraMap E (InfiniteAdeleRing E))]
    rw [← mul_assoc, hsingle, mulVec_single_one] at h1
    simpa only [M, Matrix.map_apply, Matrix.of_apply, Matrix.col_apply, Function.comp_apply] using
      h1
  have hM₂ : (↑(W.frame.2 * g.val.2 * V.frame.2⁻¹) : Matrix ι ι 𝔸ᶠ[E]) =
      M.map (algebraMap E 𝔸ᶠ[E]) := by
    ext i j : 1
    have h2 := congrArg (fun p ↦ ((W.frame.2 : Matrix ι ι _) *ᵥ p.2) i) (hcol j).symm
    rw [adelicUnitaryGroup.smul_def, rationalVectors_apply, rationalVectors_apply] at h2
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnitaryGroup.coe_finitePart, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mulVec] at h2
    have hsingle : (algebraMap E 𝔸ᶠ[E] ∘ Pi.single j (1 : E)) = Pi.single j (1 : 𝔸ᶠ[E]) := by
      ext k : 1
      simp [Pi.single_apply, apply_ite (algebraMap E 𝔸ᶠ[E])]
    rw [← mul_assoc, hsingle, mulVec_single_one] at h2
    simpa only [M, Matrix.map_apply, Matrix.of_apply, Matrix.col_apply, Function.comp_apply] using
      h2
  -- Step 2: deduce `M* J_W M = J_V` from `g ∈ G(s)` and injectivity of `E → E_∞`, then invert `M`.
  have hgram_inf : (star M * W.gram * M).map (algebraMap E (InfiniteAdeleRing E)) =
      V.gram.map (algebraMap E (InfiniteAdeleRing E)) := by
    have hstar : (star M).map (algebraMap E (InfiniteAdeleRing E)) =
        star (M.map (algebraMap E (InfiniteAdeleRing E))) := by
      ext i j : 1
      simp [Matrix.star_apply]
    rw [Matrix.map_mul, Matrix.map_mul, hstar, ← hM₁]
    calc
      star (↑(W.frame.1 * g.val.1 * V.frame.1⁻¹) : Matrix ι ι _) * W.gram.map (algebraMap E _) *
          ↑(W.frame.1 * g.val.1 * V.frame.1⁻¹)
        = star (↑V.frame.1⁻¹ : Matrix ι ι _) * (star (g.val.1 : Matrix ι ι _) *
            (star (W.frame.1 : Matrix ι ι _) * W.gram.map (algebraMap E _) *
              (W.frame.1 : Matrix ι ι _)) * (g.val.1 : Matrix ι ι _)) *
            (↑V.frame.1⁻¹ : Matrix ι ι _) := by
          simp only [Units.val_mul, star_mul, Matrix.mul_assoc]
      _ = star (↑V.frame.1⁻¹ : Matrix ι ι _) *
            diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
            (↑V.frame.1⁻¹ : Matrix ι ι _) := by
          rw [W.star_mul_gram_mul_fst, mem_unitaryGroupOf_iff.mp g.property.1]
      _ = V.gram.map (algebraMap E _) := by
          rw [V.star_inv_frame_fst_mul_diagonal, Matrix.mul_assoc, Units.mul_inv,
            Matrix.mul_one]
  have hgram : star M * W.gram * M = V.gram := by
    ext i j
    exact (algebraMap E (InfiniteAdeleRing E)).injective (congrFun₂ hgram_inf i j)
  have hu : IsUnit M :=
    isUnit_of_mul_isUnit_right (hgram.symm ▸ V.isUnit_gram : IsUnit (star M * W.gram * M))
  refine ⟨hu.unit, hgram, Units.ext ?_, Units.ext ?_⟩
  · exact hM₁
  · exact hM₂

/-- If `g ∈ G(s)` carries `Λ_V` into `Λ_W`, then `g⁻¹` carries `Λ_W` into `Λ_V`. -/
theorem mapsTo_rationalVectors_inv {V W : FramedHermitianSpace E s} {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) :
    Set.MapsTo (g⁻¹ • ·)
      (W.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      V.rationalVectors.range := by
  obtain ⟨a, _, ha₁, ha₂⟩ := exists_isometry_of_mapsTo_rationalVectors hg
  have hg₁ : V.frame.1 * g⁻¹.val.1 * W.frame.1⁻¹ =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a⁻¹ := by
    have h := congrArg (·⁻¹) ha₁
    simpa [Subgroup.coe_inv, Prod.fst_inv, mul_assoc] using h
  have hg₂ : V.frame.2 * g⁻¹.val.2 * W.frame.2⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a⁻¹ := by
    have h := congrArg (·⁻¹) ha₂
    simpa [Subgroup.coe_inv, Prod.snd_inv, mul_assoc] using h
  rintro _ ⟨γ, rfl⟩
  exact ⟨(↑a⁻¹ : Matrix ι ι E) *ᵥ γ, (smul_rationalVectors_of_frame_mul hg₁ hg₂ γ).symm⟩

/-- An element `g ∈ G(s)` belongs to the rational points `Γ_V` if and only if it maps `Λ_V` into
`Λ_V`. -/
theorem mem_rationalPoints_iff_mapsTo_rationalVectors (g : adelicUnitaryGroup E s) :
    g ∈ V.rationalPoints ↔
      Set.MapsTo (g • ·)
        (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        V.rationalVectors.range := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [rationalPoints_def, MonoidHom.mem_range] at hg
    obtain ⟨γ, rfl⟩ := hg
    rintro _ ⟨v, rfl⟩
    refine ⟨((γ : GL ι E) : Matrix ι ι E) *ᵥ v, ?_⟩
    exact (smul_rationalVectors_of_frame_mul (V := V) (W := V) (g := V.rationalEmbedding γ)
      (a := (γ : GL ι E)) (by simp [coe_rationalEmbedding, mul_assoc])
      (by simp [coe_rationalEmbedding, mul_assoc]) v).symm
  · obtain ⟨a, ha, ha₁, ha₂⟩ := exists_isometry_of_mapsTo_rationalVectors hg
    rw [rationalPoints_def, MonoidHom.mem_range]
    refine ⟨⟨a, mem_unitaryGroupOf_iff.mpr ha⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [coe_rationalEmbedding]
      have h := congrArg (fun x ↦ V.frame.1⁻¹ * x * V.frame.1) ha₁
      simpa [mul_assoc] using h.symm
    · rw [coe_rationalEmbedding]
      have h := congrArg (fun x ↦ V.frame.2⁻¹ * x * V.frame.2) ha₂
      simpa [mul_assoc] using h.symm

/-- If `g₁, g₂ ∈ G(s)` both map `Λ_V` into `Λ_W`, then `g₂ * g₁⁻¹ ∈ Γ_W`. -/
theorem mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors {V W : FramedHermitianSpace E s}
    {g₁ g₂ : adelicUnitaryGroup E s}
    (hg₁ : Set.MapsTo (g₁ • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range)
    (hg₂ : Set.MapsTo (g₂ • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) :
    g₂ * g₁⁻¹ ∈ W.rationalPoints := by
  rw [mem_rationalPoints_iff_mapsTo_rationalVectors]
  intro x hx
  dsimp only
  rw [mul_smul]
  exact hg₂ (mapsTo_rationalVectors_inv hg₁ hx)

end TauCeti.FramedHermitianSpace
