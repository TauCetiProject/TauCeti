/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ShearInvariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Existence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean.Bordered
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.UnipotentInvariance
import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation

/-!
# Singularity of shear invariant partial means

Let `V` be a hermitian space over a CM field `E` with an adelic frame, `D` a rational isotropic
splitting of `V` with frame `k`, and `u` a column of the core of `D`. Let `f` be a continuous
function on the adelic unitary group, left invariant under the rational points, and `f⁺` its partial
mean along `u` at a matrix `T` over `E`.

This file shows that a partial mean invariant under the shears along `ι u` at a nonempty set `U` of
finite places (`TauCeti.FramedHermitianSpace.ShearInvariant`) is invariant under a whole adelic
unipotent radical. First `f⁺` agrees with the Fourier coefficient of `f` along the frame `(ι u, k)`
at the block matrix `0 ⊕ T`. That coefficient is invariant under the rational unipotent elements of
the splitting along `ι u` and under those supported on `U`, and together these are dense.

## Main results

* `TauCeti.IsotropicSplitting.partialMean_adelicCenter_mul_of_shearInvariant` and
  `TauCeti.IsotropicSplitting.centerCoeff_fromBlocks_eq_partialMean_of_shearInvariant`: if `f⁺` is
  shear invariant at `g`, then `f⁺(z_A(z) g) = f⁺(g)`, and `f⁺(g)` is the coefficient at `0 ⊕ T`.
* `TauCeti.IsotropicSplitting.partialMean_adelicUnipotent_mul_of_shearInvariant`: if `f⁺` is shear
  invariant at every point of the stabiliser of `e k`, then `f⁺(n g) = f⁺(g)` for `g` and `n g` in
  this stabiliser and `n` in the adelic unipotent radical of the stabiliser of the line of `ι u`.
  This assumes a splitting with frame `(ι u, k)`. By
  `TauCeti.IsotropicSplitting.partialMean_adelicUnipotent_mul_of_shearInvariant_of_isPrimitiveRoot`
  the assumption can be dropped if `E` contains primitive fourth and seventh roots of unity.

## Attribution

The results are `New.Space.Splitting.ShearInvariant.partialMean_radicalCentre_mul`,
`New.Space.Splitting.ShearInvariant.borderedCentreCoeff_eq`,
`New.Space.Splitting.borderedCentreCoeff_radicalElement_mul` and
`New.Space.Splitting.partialMean_radicalElement_mul`, in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ n₂ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}

namespace IsotropicSplitting

variable (D : IsotropicSplitting V.gram V₀.gram p)

/-- The column `ι u` is orthogonal to the frame `k`. -/
private theorem lCoord_mul_k_eq_zero {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u) : A.lCoord * D.k = 0 := by
  rw [lCoord_def, hA, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ D.k, D.gram_ιk, Matrix.mul_zero]

/-- The centre of the radical for a splitting `A` with frame the column `ι u` of the core of `D`
fixes the frame of `D`. -/
theorem adelicCenter_mem_frameStabilizer_of_k_eq {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u) (e : 𝔸[E])
    (z : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    A.adelicCenter z ∈ D.frameStabilizer e := by
  have hl := D.lCoord_mul_k_eq_zero hA
  refine D.mem_frameStabilizer_of_mul_k ?_ ?_ e
  · rw [adelicCenter_fst, val_shear, infiniteSplitting_lCoord, infiniteSplitting_k D]
    simp [Matrix.add_mul, Matrix.mul_assoc, ← Matrix.map_mul, hl]
  · rw [adelicCenter_snd, val_shear, finiteSplitting_lCoord, finiteSplitting_k D]
    simp [Matrix.add_mul, Matrix.mul_assoc, ← Matrix.map_mul, hl]

/-- The frame `(ι u, k)` has a left inverse. -/
private theorem exists_mul_fromCols_eq_one {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u) :
    ∃ L : Matrix (Unit ⊕ p) n E, L * fromCols (D.ι * u) D.k = 1 := by
  have h : A.kCoord * (D.ι * u) = 1 := hA ▸ A.kCoord_mul_k
  -- correct the coordinate along `ι u` so that it vanishes on `k`
  refine ⟨fromRows (A.kCoord - A.kCoord * D.k * D.kCoord) D.kCoord, ?_⟩
  rw [fromRows_mul_fromCols, ← fromBlocks_one]
  congr 1 <;> simp [Matrix.sub_mul, Matrix.mul_assoc, h]

/-- The frame `(ι u, k)` is isotropic. -/
private theorem conjTranspose_fromCols_mul_gram_mul_eq_zero {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u) :
    (fromCols (D.ι * u) D.k)ᴴ * V.gram * fromCols (D.ι * u) D.k = 0 := by
  have h₁ : (D.ι * u)ᴴ * V.gram * (D.ι * u) = 0 := hA ▸ A.gram_kk
  have h₂ : (D.ι * u)ᴴ * V.gram * D.k = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D.k,
      D.gram_ιk, Matrix.mul_zero]
  have h₃ : D.kᴴ * V.gram * (D.ι * u) = 0 := by rw [← Matrix.mul_assoc, D.gram_kι, Matrix.zero_mul]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols, h₁, h₂,
    h₃, D.gram_kk, fromBlocks_zero]

/-! ### Singularity of the partial means -/

section Singular

open GlobalNumberFields FramedHermitianSpace

variable {D} {j : Eˣ} (hj : star (j : E) = -j) {u : Matrix n₀ Unit E}
  {A : IsotropicSplitting V.gram V₁.gram Unit} {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)}
  (hA : A.k = D.ι * u) (hC : C.k = fromCols (D.ι * u) D.k)

include hA in
/-- The column `u` of the core is isotropic, since `ι u` is the frame of a splitting. -/
private theorem conjTranspose_mul_gram_mul_eq_zero : uᴴ * V₀.gram * u = 0 := by
  have h := A.gram_kk
  rw [hA, conjTranspose_mul] at h
  simpa only [Matrix.mul_assoc, ← D.gram_ιι] using h

include hj hA hC in
/-- `z_A(z)` commutes with `z_D(N)`. -/
private theorem commute_adelicCenter_adelicCenter
    (N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (z : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    Commute (D.adelicCenter N) (A.adelicCenter z) := by
  -- both lie in the centre for `C`, which is commutative
  have hN := D.adelicCenter_eq_mul_adelicLineShift_mul hj hA hC
    (fromBlocks 0 0 0 N.1, fromBlocks 0 0 0 N.2)
  have hz := D.adelicCenter_eq_mul_adelicLineShift_mul hj hA hC
    (fromBlocks z.1 0 0 0, fromBlocks z.2 0 0 0)
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, conjTranspose_zero, sub_zero, ← Prod.zero_eq_mk, adelicLineShift_zero,
    adelicCenter_zero, mul_one, one_mul] at hN hz
  rw [← hN, ← hz, Commute, SemiconjBy, ← adelicCenter_add, ← adelicCenter_add, add_comm]

include hA hC in
/-- `z_A(z)` commutes with the line shift `n_u(b)`. -/
private theorem commute_adelicLineShift_adelicCenter
    (b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (z : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    Commute (D.adelicLineShift hj u b) (A.adelicCenter z) := by
  have hb := D.adelicCenter_eq_mul_adelicLineShift_mul hj hA hC
    (fromBlocks 0 (-b.1) 0 0, fromBlocks 0 (-b.2) 0 0)
  have hz := D.adelicCenter_eq_mul_adelicLineShift_mul hj hA hC
    (fromBlocks z.1 0 0 0, fromBlocks z.2 0 0 0)
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, conjTranspose_zero, sub_zero, zero_sub, neg_neg, ← Prod.zero_eq_mk,
    adelicLineShift_zero, adelicCenter_zero, mul_one, one_mul] at hb hz
  rw [← hb, ← hz, Commute, SemiconjBy, ← adelicCenter_add, ← adelicCenter_add, add_comm]

variable {f : adelicUnitaryGroup E s → ℂ} (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
  (hf : Continuous f) {T : Matrix p p E} {U : Set (HeightOneSpectrum (𝓞 E))} (hU : U.Nonempty)
include hA hC hΓ hf hU

/-- **Shear invariance gives invariance under the centre.** Let `A` and `C` be splittings with
frames `ι u` and `(ι u, k)`, and `f` continuous and left invariant under the rational points. If the
partial mean `f⁺` along `u` is shear invariant along `ι u` at `g` for a nonempty set of finite
places, then `f⁺(z_A(z) g) = f⁺(g)` for every adelic `z`. -/
theorem partialMean_adelicCenter_mul_of_shearInvariant {g : adelicUnitaryGroup E s}
    (h : V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    (z : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    D.partialMean hj u T f (A.adelicCenter z * g) = D.partialMean hj u T f g := by
  -- `z` over `E` plus `z` supported on `U` is dense
  refine congrFun (Continuous.ext_on
    (AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported hU 1)
    (f := fun z ↦ D.partialMean hj u T f (A.adelicCenter z * g))
    ((D.continuous_partialMean hj hΓ hf (conjTranspose_mul_gram_mul_eq_zero hA) T).comp
      (A.continuous_adelicCenter.mul continuous_const)) continuous_const ?_) z
  rintro _ ⟨ξ, a, ha, rfl⟩
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, inv_one, Matrix.one_mul]
  -- a rational element of the centre commutes with the shifts and does not change `f_{D,T}`
  have hrat (x : adelicUnitaryGroup E s) : D.partialMean hj u T f
      (A.adelicCenter (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) * x) =
        D.partialMean hj u T f x := by
    simp only [partialMean_def]
    congr with b
    rw [← mul_assoc, (commute_adelicLineShift_adelicCenter hj hA hC b _).eq, mul_assoc,
      D.centerCoeff_mul_of_mem_rationalPoints hΓ (A.adelicCenter_mem_rationalPoints ξ)
        (commute_adelicCenter_adelicCenter hj hA hC · _)]
  -- an element of the centre supported on `U` is a shear
  have hsupp : D.partialMean hj u T f (A.adelicCenter (0, a) * g) = D.partialMean hj u T f g := by
    rw [← hA] at h
    rw [A.adelicCenter_eq_adelicUnipotent_smul hj]
    simpa only [smul_comm _ (algebraMap E 𝔸ᶠ[E] (-(2 * j))) a, ha, smul_zero,
      Prod.mk_zero_zero] using
      h.apply_adelicUnipotent_indicatorOne_smul_mul hj 0 (algebraMap E 𝔸ᶠ[E] (-(2 * j)) • a)
  rw [show (ξ.map (algebraMap E (InfiniteAdeleRing E)), ξ.map (algebraMap E 𝔸ᶠ[E]) + a) =
    (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) + (0, a) by simp, adelicCenter_add, mul_assoc,
    hrat, hsupp]

/-- If the partial mean `f⁺` along `u` is shear invariant along `ι u` at `g` for a nonempty set of
finite places, then `f⁺(g)` is the coefficient of `f` along the frame `(ι u, k)` at `0 ⊕ T`. -/
theorem centerCoeff_fromBlocks_eq_partialMean_of_shearInvariant {g : adelicUnitaryGroup E s}
    (h : V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g) :
    C.centerCoeff (fromBlocks 0 0 0 T) f g = D.partialMean hj u T f g := by
  simp only [D.centerCoeff_fromBlocks_eq_quotientMean_partialMean hj hA hC hΓ hf,
    partialMean_adelicCenter_mul_of_shearInvariant hj hA hC hΓ hf hU h,
    AddSubgroup.quotientMean_const]

omit hU in
/-- The coefficient along the frame `(ι u, k)` at `0 ⊕ T` is left invariant under the rational
unipotent elements of `A`, which act on that frame by unipotent matrices fixing `0 ⊕ T`. -/
private theorem centerCoeff_fromBlocks_rational_adelicUnipotent_mul (ξ : Matrix n₁ Unit E)
    (β : Matrix Unit Unit E) (g : adelicUnitaryGroup E s) :
    C.centerCoeff (fromBlocks 0 0 0 T) f (A.adelicUnipotent hj
      ((V₁.frame.1 : Matrix n₁ n₁ (InfiniteAdeleRing E))⁻¹ * ξ.map (algebraMap E _),
        (V₁.frame.2 : Matrix n₁ n₁ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _))
      (β.map (algebraMap E _), β.map (algebraMap E _)) * g) =
        C.centerCoeff (fromBlocks 0 0 0 T) f g := by
  have hl := D.lCoord_mul_k_eq_zero hA
  have hk : ((A.unipotent hj ξ β : GL n E) : Matrix n n E) * C.k =
      C.k * fromBlocks 1 (ξᴴ * V₁.gram * (A.ιCoord * D.k)) 0 1 := by
    rw [hC, ← hA, mul_fromCols, unipotent_mul_k, fromCols_mul_fromBlocks]
    congr 1
    · simp
    · simp [val_unipotent, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hl, add_comm]
  rw [A.adelicUnipotent_eq_rationalEmbedding, C.centerCoeff_rationalEmbedding_mul hΓ hf hk]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

/-- **Invariance of the coefficient under the radical.** Let `A` and `C` be splittings with frames
`ι u` and `(ι u, k)`, and `f` continuous and left invariant under the rational points. Suppose that
for a nonempty set of finite places the partial mean `f⁺` along `u` is shear invariant along `ι u`
at every point `z_A(z) g`. Then the coefficient of `f` along `C` at `0 ⊕ T` has the same value at
`g` and at `n g`, for every adelic unipotent element `n` of `A`. -/
theorem centerCoeff_fromBlocks_adelicUnipotent_mul_of_shearInvariant {g : adelicUnitaryGroup E s}
    (h : ∀ z, V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) (A.adelicCenter z * g))
    (c : Matrix n₁ Unit (InfiniteAdeleRing E) × Matrix n₁ Unit 𝔸ᶠ[E])
    (b : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]) :
    C.centerCoeff (fromBlocks 0 0 0 T) f (A.adelicUnipotent hj c b * g) =
      C.centerCoeff (fromBlocks 0 0 0 T) f g := by
  refine A.apply_adelicUnipotent_mul_eq_of_forall_indicatorOne_smul hj hU
    (C.continuous_centerCoeff hΓ hf _)
    (centerCoeff_fromBlocks_rational_adelicUnipotent_mul hj hA hC hΓ hf) (fun c b ↦ ?_) c b
  -- an element supported on `U` is a shear, and commutes with the centre
  simp only [D.centerCoeff_fromBlocks_eq_quotientMean_partialMean hj hA hC hΓ hf]
  congr with z
  have hz := h z
  rw [← hA] at hz
  rw [← mul_assoc, (A.commute_adelicCenter_adelicUnipotent hj z _ _).eq, mul_assoc,
    hz.apply_adelicUnipotent_indicatorOne_smul_mul hj c b]

/-- **Singularity of the partial means.** Let `u` be a column of the core of `D`, let `A` and `C` be
splittings of the same space with frames `ι u` and `(ι u, k)`, and let `f` be continuous and left
invariant under the rational points. Let `e` be an adele, and suppose that for a nonempty set of
finite places the partial mean `f⁺` along `u` is shear invariant along `ι u` at every point of the
stabiliser of `e k`. If `g` and `n g` lie in this stabiliser, for an adelic element `n` of the
unipotent radical of the stabiliser of the line of `ι u`, then `f⁺(n g) = f⁺(g)`. -/
theorem partialMean_adelicUnipotent_mul_of_shearInvariant {e : 𝔸[E]}
    (h : ∀ g ∈ D.frameStabilizer e, V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {g : adelicUnitaryGroup E s} (hg : g ∈ D.frameStabilizer e)
    {c : Matrix n₁ Unit (InfiniteAdeleRing E) × Matrix n₁ Unit 𝔸ᶠ[E]}
    {b : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]}
    (hng : A.adelicUnipotent hj c b * g ∈ D.frameStabilizer e) :
    D.partialMean hj u T f (A.adelicUnipotent hj c b * g) = D.partialMean hj u T f g := by
  rw [← centerCoeff_fromBlocks_eq_partialMean_of_shearInvariant hj hA hC hΓ hf hU (h _ hng),
    ← centerCoeff_fromBlocks_eq_partialMean_of_shearInvariant hj hA hC hΓ hf hU (h _ hg)]
  exact centerCoeff_fromBlocks_adelicUnipotent_mul_of_shearInvariant hj hA hC hΓ hf hU
    (fun z ↦ h _ (mul_mem (D.adelicCenter_mem_frameStabilizer_of_k_eq hA e z) hg)) c b

omit hC in
/-- **Singularity of the partial means over a field with enough roots of unity.** If `E` contains
primitive fourth and seventh roots of unity, then every isotropic frame is the frame of a splitting,
so `partialMean_adelicUnipotent_mul_of_shearInvariant` holds without a splitting with frame
`(ι u, k)` being given: if `f⁺` is shear invariant along `ι u` at every point of the stabiliser of
`e k`, for a nonempty set of finite places, then `f⁺(n g) = f⁺(g)` whenever `g` and `n g` lie in
this stabiliser and `n` is an adelic unipotent element of the splitting `A` with frame `ι u`. -/
theorem partialMean_adelicUnipotent_mul_of_shearInvariant_of_isPrimitiveRoot {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {e : 𝔸[E]}
    (h : ∀ g ∈ D.frameStabilizer e, V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {g : adelicUnitaryGroup E s} (hg : g ∈ D.frameStabilizer e)
    {c : Matrix n₁ Unit (InfiniteAdeleRing E) × Matrix n₁ Unit 𝔸ᶠ[E]}
    {b : Matrix Unit Unit (InfiniteAdeleRing E) × Matrix Unit Unit 𝔸ᶠ[E]}
    (hng : A.adelicUnipotent hj c b * g ∈ D.frameStabilizer e) :
    D.partialMean hj u T f (A.adelicUnipotent hj c b * g) = D.partialMean hj u T f g := by
  obtain ⟨_, _, _, C, hC⟩ := V.exists_isotropicSplitting_k_eq h₄ h₇
    (D.exists_mul_fromCols_eq_one hA) (D.conjTranspose_fromCols_mul_gram_mul_eq_zero hA)
  exact partialMean_adelicUnipotent_mul_of_shearInvariant hj hA hC hΓ hf hU h hg hng

end Singular

end IsotropicSplitting

end TauCeti
