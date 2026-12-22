/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Elements of the adelic unitary group carrying rational vectors to rational vectors

Let `V = (J_V, x_V)` and `W = (J_W, x_W)` be hermitian spaces over a CM field `E` with adelic
frames of the same signs `s` (`TauCeti.FramedHermitianSpace`), with rational vectors `Λ_V` and
`Λ_W` (`TauCeti.FramedHermitianSpace.rationalVectors`).

An element `g ∈ G(s)` carrying `Λ_V` into `Λ_W` conjugates the frames by a rational isometry
`a ∈ GL_ι(E)` with `a* J_W a = J_V`, so `g⁻¹` carries `Λ_W` into `Λ_V`
(`TauCeti.FramedHermitianSpace.mapsTo_rationalVectors_inv`), the stabilizer of `Λ_V` in `G(s)` is
exactly `Γ_V` (`TauCeti.FramedHermitianSpace.mem_rationalPoints_iff_mapsTo_rationalVectors`), and
any two elements carrying `Λ_V` into `Λ_W` differ on the left by an element of `Γ_W`
(`TauCeti.FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors`). Conversely,
any rational isometry `a* J_W a = J_V` produces `g ∈ G(s)` carrying `Λ_V` into `Λ_W`
(`TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq`).

## Main results

* `TauCeti.FramedHermitianSpace.smul_rationalVectors_of_frame_mul`: if `x_W g x_V⁻¹ = a` for a
  rational `a ∈ GL_ι(E)`, then `g • V.rationalVectors γ = W.rationalVectors (a *ᵥ γ)`.
* `TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq`: a rational
  isometry `a* J_W a = J_V` produces `g ∈ G(s)` carrying `Λ_V` into `Λ_W`.
* `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors`: if
  `g ∈ G(s)` carries `Λ_V` into `Λ_W`, then `W.frame * g * V.frame⁻¹` is the diagonal image of a
  rational isometry `a ∈ GL_ι(E)` with `a* J_W a = J_V`.
* `TauCeti.FramedHermitianSpace.mapsTo_rationalVectors_inv`: if `g` carries `Λ_V` into `Λ_W`, then
  `g⁻¹` carries `Λ_W` into `Λ_V`.
* `TauCeti.FramedHermitianSpace.mem_rationalPoints_iff_mapsTo_rationalVectors`: `g ∈ Γ_V` if and
  only if `g` carries `Λ_V` into `Λ_V`.
* `TauCeti.FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors`: two elements
  carrying `Λ_V` into `Λ_W` differ on the left by an element of `Γ_W`.

## Provenance

Adapted from `New.Space.exists_mapsTo_ratVectors` in `src/Lib/Weil/Construction/CanonicalTheta.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One component ring at a time

The infinite and the finite component of a frame are matrices over `E_∞` and `𝔸_f`. The three
lemmas below treat both at once, for a ring homomorphism from the rational coefficients `K` to an
arbitrary commutative ring `R`. -/

section Component

variable {K R : Type*} [CommRing K] [CommRing R]

/-- If `x_W g x_V⁻¹` is the image of the rational matrix `a`, then `g x_V⁻¹ γ = x_W⁻¹ (a γ)`. -/
private theorem mulVec_inv_mulVec_comp (f : K →+* R) {x_V x_W g : GL ι R} {a : GL ι K}
    (h : x_W * g * x_V⁻¹ = GeneralLinearGroup.map f a) (γ : ι → K) :
    (g : Matrix ι ι R) *ᵥ ((↑x_V⁻¹ : Matrix ι ι R) *ᵥ (f ∘ γ)) =
      (↑x_W⁻¹ : Matrix ι ι R) *ᵥ (f ∘ ((a : Matrix ι ι K) *ᵥ γ)) := by
  have hγ : f ∘ ((a : Matrix ι ι K) *ᵥ γ) = (↑(x_W * g * x_V⁻¹) : Matrix ι ι R) *ᵥ (f ∘ γ) := by
    rw [h, GeneralLinearGroup.val_map_apply]
    exact funext (f.map_mulVec _ _)
  simp only [hγ, mulVec_mulVec, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]

/-- If `g x_V⁻¹` sends the `j`-th standard basis vector to `x_W⁻¹` times the `j`-th column of the
rational matrix `M`, for every `j`, then `x_W g x_V⁻¹` is the image of `M`. -/
private theorem val_mul_mul_inv_eq_map (f : K →+* R) {x_V x_W g : GL ι R} {M : Matrix ι ι K}
    (h : ∀ j, (g : Matrix ι ι R) *ᵥ ((↑x_V⁻¹ : Matrix ι ι R) *ᵥ (f ∘ Pi.single j 1)) =
      (↑x_W⁻¹ : Matrix ι ι R) *ᵥ (f ∘ M.col j)) :
    (↑(x_W * g * x_V⁻¹) : Matrix ι ι R) = M.map f := by
  refine ext_col fun j ↦ ?_
  have hsingle : f ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
    ext k
    simp [Pi.single_apply, apply_ite f]
  have hj := congrArg ((x_W : Matrix ι ι R) *ᵥ ·) (h j)
  simp only [hsingle, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
    mulVec_single_one] at hj
  exact hj

/-- If the frames `x_V` and `x_W` carry `J_V` and `J_W` to the same matrix `D`, and the rational
matrix `a` satisfies `a* J_W a = J_V`, then `x_W⁻¹ a x_V` is in the unitary group of `D`. -/
private theorem inv_mul_map_mul_mem_unitaryGroupOf [StarRing K] [StarRing R] {f : K →+* R}
    (hf : ∀ x, f (star x) = star (f x)) {x_V x_W : GL ι R} {a : GL ι K} {J_V J_W : Matrix ι ι K}
    {D : Matrix ι ι R} (hV : star (x_V : Matrix ι ι R) * J_V.map f * x_V = D)
    (hW : star (x_W : Matrix ι ι R) * J_W.map f * x_W = D)
    (ha : star (a : Matrix ι ι K) * J_W * a = J_V) :
    x_W⁻¹ * GeneralLinearGroup.map f a * x_V ∈ unitaryGroupOf D := by
  have haV : star (↑(GeneralLinearGroup.map f a * x_V) : Matrix ι ι R) * J_W.map f *
      (↑(GeneralLinearGroup.map f a * x_V) : Matrix ι ι R) = D := by
    rw [← hV, ← ha, star_eq_conjTranspose (a : Matrix ι ι K), ← conjTranspose_map_mul_mul hf]
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose,
      conjTranspose_mul, Matrix.mul_assoc]
  -- `x_W⁻¹ a x_V` is the conjugate by `x_W` of the isometry `a x_V x_W⁻¹` of `J_W`.
  have h := inv_mul_mul_mem_unitaryGroupOf hW
    (mem_unitaryGroupOf_iff.mpr (Units.star_mul_inv_mul_eq_of_star_mul_mul_eq haV hW))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

end Component

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {s : ι → ℤˣ}

/-! ### Transport of rational vectors -/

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
  rw [adelicUnitaryGroup.smul_eq_mulVec, rationalVectors_apply, rationalVectors_apply,
    mulVec_inv_mulVec_comp _ hg₁, mulVec_inv_mulVec_comp _ hg₂]

/-- A rational isometry `a* J_W a = J_V` gives an element `g ∈ G(s)` carrying `Λ_V` into `Λ_W`. -/
theorem exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq {V W : FramedHermitianSpace E s}
    {a : GL ι E} (ha : star (a : Matrix ι ι E) * W.gram * a = V.gram) :
    ∃ g : adelicUnitaryGroup E s,
      Set.MapsTo (g • ·) (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        W.rationalVectors.range := by
  -- The element `x_W⁻¹ a x_V` lies in `G(s)`, and it carries `x_V⁻¹ γ` to `x_W⁻¹ (a γ)`.
  let g : adelicUnitaryGroup E s :=
    ⟨(W.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a * V.frame.1,
        W.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a * V.frame.2),
      inv_mul_map_mul_mem_unitaryGroupOf (fun x ↦ algebraMap_star_comm x) V.star_mul_gram_mul_fst
        W.star_mul_gram_mul_fst ha,
      unitaryGroupOf_one.le (inv_mul_map_mul_mem_unitaryGroupOf (fun x ↦ algebraMap_star_comm x)
        V.star_mul_gram_mul_snd W.star_mul_gram_mul_snd ha)⟩
  refine ⟨g, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact ⟨(a : Matrix ι ι E) *ᵥ γ, (smul_rationalVectors_of_frame_mul (g := g)
    (by simp [g, mul_assoc]) (by simp [g, mul_assoc]) γ).symm⟩

/-- If `g ∈ G(s)` carries `Λ_V` into `Λ_W`, then `W.frame * g * V.frame⁻¹` is the diagonal image
of a rational isometry `a ∈ GL_ι(E)` with `a* J_W a = J_V`. -/
theorem exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors {V W : FramedHermitianSpace E s}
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
  let M : Matrix ι ι E := (Matrix.of col)ᵀ
  simp only [adelicUnitaryGroup.smul_eq_mulVec, rationalVectors_apply, Prod.ext_iff] at hcol
  have hM₁ := val_mul_mul_inv_eq_map (M := M) (algebraMap E (InfiniteAdeleRing E))
    fun j ↦ (hcol j).1.symm
  have hM₂ := val_mul_mul_inv_eq_map (M := M) (algebraMap E 𝔸ᶠ[E]) fun j ↦ (hcol j).2.symm
  -- Step 2: deduce `M* J_W M = J_V` from `g ∈ G(s)` and injectivity of `E → E_∞`, then invert `M`.
  have hgram_inf : (star M * W.gram * M).map (algebraMap E (InfiniteAdeleRing E)) =
      V.gram.map (algebraMap E (InfiniteAdeleRing E)) := by
    rw [star_eq_conjTranspose, ← conjTranspose_map_mul_mul (fun x ↦ algebraMap_star_comm x), ← hM₁,
      ← star_eq_conjTranspose]
    exact Units.star_mul_inv_mul_eq_of_star_mul_mul_eq
      (star_mul_mul_mul_eq_of_mem_unitaryGroupOf W.star_mul_gram_mul_fst g.property.1)
      V.star_mul_gram_mul_fst
  have hgram : star M * W.gram * M = V.gram :=
    Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective hgram_inf
  have hu : IsUnit M := by
    refine isUnit_of_mul_isUnit_right (x := star M * W.gram) ?_
    rw [hgram]
    exact V.isUnit_gram
  refine ⟨hu.unit, hgram, Units.ext ?_, Units.ext ?_⟩
  · rw [hM₁, GeneralLinearGroup.val_map_apply, hu.unit_spec]
  · rw [hM₂, GeneralLinearGroup.val_map_apply, hu.unit_spec]

/-- If `g ∈ G(s)` carries `Λ_V` into `Λ_W`, then `g⁻¹` carries `Λ_W` into `Λ_V`. -/
theorem mapsTo_rationalVectors_inv {V W : FramedHermitianSpace E s} {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) :
    Set.MapsTo (g⁻¹ • ·)
      (W.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      V.rationalVectors.range := by
  obtain ⟨a, _, ha₁, ha₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hg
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
theorem mem_rationalPoints_iff_mapsTo_rationalVectors (V : FramedHermitianSpace E s)
    (g : adelicUnitaryGroup E s) :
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
  · obtain ⟨a, ha, ha₁, ha₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hg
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
