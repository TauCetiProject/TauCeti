/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LocalDatum
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame

/-!
# Plane data and their constant terms

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity,
and let `π : 𝔸_f → F` read a set `A` of finite places disjoint from its conjugate
(`TauCeti.ReadsAt O A π`), for instance the projection to the product `E_A` of the completions at
a finite set `A` (`TauCeti.readsAt_restrictAt`). Let `D` be a base-adapted isotropic splitting of
a framed hermitian space `S′` over `S` along `p` and `T′` a framed hermitian space on `m′`, with an
identification `σ : b ⊕ m′ ≃ n′` of the coordinates of `S′`, let `χ` be a locally constant
multiplicative character of `O` and `y` an integral `b × n` matrix.

* The **plane row datum** (`TauCeti.IsotropicSplitting.planeRowDatum`) is the standard row datum
  of `y` composed with the projection `S′ → S`, read in the coordinates `σ`: the function
  `x ↦ χ⁻¹(det(y I^∨; x))` on the `m′ × n′` matrices `x` with `(y I^∨; x) ∈ GL_{n′}(O)`, and `0`
  elsewhere, where `I^∨` is the coordinate of the core in the adapted frame of `D`
  (`TauCeti.IsotropicSplitting.adaptedFrame`).
* The **plane datum** (`TauCeti.WeilData.planeDatum`) is the local datum on `Hom(S′, T′)` of a Fock
  vector `v` and the plane row datum.
* The **plane constant term** (`TauCeti.WeilData.planeConstantTerm`) is the constant term along
  `D` (`TauCeti.IsotropicSplitting.constantTerm`), at a Levi point `m(u, g)`, of the theta integral
  (`TauCeti.WeilData.localThetaIntegral`) of `(S′, T′)` at the plane datum, for an automorphic
  character `a` of `U(1)`, a form `θ` invariant under the rational vectors of `Hom(S′, T′)` and a
  measure `μ` on `G(t′)`.

## Main definitions

* `TauCeti.IsotropicSplitting.planeRow`: the integral matrix `y I^∨` in the coordinates `σ`.
* `TauCeti.IsotropicSplitting.planeRowDatum`: the standard row datum composed with the projection
  to the core.
* `TauCeti.WeilData.planeDatum`: the plane datum.
* `TauCeti.WeilData.planeConstantTerm`: the constant term along `D` of the theta integral of the
  plane datum.

## Main results

* `TauCeti.IsotropicSplitting.planeRowDatum_apply_eq_zero_of_mul_K_eq_zero`: the plane row datum
  vanishes at every `x` with `x K = 0`, for the frame `K` of the adapted frame of `D`.
* `TauCeti.WeilData.planeDatum_add`, `TauCeti.WeilData.planeDatum_smul`,
  `TauCeti.WeilData.planeConstantTerm_smul` and the `_zero` lemmas: the plane datum is linear in
  the Fock vector, and the plane constant term is homogeneous in it.

## References

Ported from `New.Exchange.planeDatum` and `New.Exchange.planeConstantTerm` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the character of the Weil
representation is `ν⁻¹ υ₁^⌊n/2⌋` for the bundled split tame character `𝔠 = (ν, A)`, the local
character is `χ_𝔠`, the finite places are read through the completions at `A`, the splitting is
along a line and the measure is the quotient measure of `[U(T)]`; here the character `a`, the
local character `χ`, the reading map `π`, the rank `p` of the splitting and the measure `μ` are
parameters.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-! ### The plane row datum -/

namespace IsotropicSplitting

variable {n n' p b m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {D : IsotropicSplitting S'.gram S.gram p}
  (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O)

/-- The integral `b × (b ⊕ m′)` matrix `y I^∨`, read in the coordinates `σ` of `S′`: the matrix
`y` composed with the projection `S′ → S` of the adapted frame of `D`. -/
def planeRow : Matrix b (b ⊕ m') O :=
  Matrix.of fun i j ↦ ⟨(y.map Subtype.val * (adaptedFrame hD h).dualI) i (σ j),
    Matrix.mul_apply_mem (fun i k ↦ (y i k).property) (adaptedFrame hD h).mem_dualI i (σ j)⟩

/-- The entries of `planeRow` are those of `y I^∨`, read in the coordinates `σ`. -/
@[simp]
theorem coe_planeRow_apply (i : b) (j : b ⊕ m') :
    (planeRow hD h σ y i j : F) = (y.map Subtype.val * (adaptedFrame hD h).dualI) i (σ j) :=
  (rfl)

variable [Fintype b] [DecidableEq b] [Fintype m'] [DecidableEq m'] (χ : MulChar O ℂ)
  (hχ : IsLocallyConstant χ)

/-- The **plane row datum** of an integral `b × n` matrix `y`: the standard row datum of `y`
composed with the projection `S′ → S` of the adapted frame of `D`, in the coordinates `σ` of `S′`.
It sends an `m′ × n′` matrix `x` to `χ⁻¹(det(y I^∨; x))` if the matrix with the rows of `y I^∨`
and of `x` (columns in the order `σ`) lies in `GL_{n′}(O)`, and to `0` otherwise. -/
def planeRowDatum : LocallyConstant.compactlySupported ℂ (m' × n' → F) ℂ :=
  haveI := h.isTopologicalRing
  O.standardRowSchwartzBruhat h.isOpen h.isCompact χ hχ σ
    ((planeRow hD h σ y).submatrix id σ.symm)

/-- The plane row datum at `x` is the standard row datum of `y I^∨` at `x`, both read in the
coordinates `σ`. -/
@[simp]
theorem planeRowDatum_apply (x : m' × n' → F) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) x =
      O.standardRowDatum χ (planeRow hD h σ y) (Matrix.of fun i j ↦ x (i, σ j)) := by
  have := h.isTopologicalRing
  rw [planeRowDatum, Subring.standardRowSchwartzBruhat_apply, submatrix_submatrix,
    Equiv.symm_comp_self, Function.comp_id, submatrix_id_id]

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

/-- The plane row datum vanishes at every `m′ × n′` matrix `X` with `X K = 0`, for the frame `K`
of the adapted frame of `D`, when `p` is nonempty and `F` nontrivial: on the support of the datum
the rows of `y I^∨` and of `X` form an invertible matrix, which cannot kill `K` since `I^∨ K = 0`
and `K^∨ K = 1`. -/
theorem planeRowDatum_apply_eq_zero_of_mul_K_eq_zero [Nonempty p] [Nontrivial F]
    {X : Matrix m' n' F}
    (hX : X * (adaptedFrame hD h).K = 0) :
    (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (fun q ↦ X q.1 q.2) = 0 := by
  set fr := adaptedFrame hD h
  rw [planeRowDatum_apply]
  by_contra hne
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hne
  set M := fromRows (planeRow hD h σ y) x₀
  -- Read in `F`, `M` is the matrix with the rows of `y I^∨` and of `X`, columns in the order `σ`.
  have hM : M.map Subtype.val =
      (fromRows (y.map Subtype.val * fr.dualI) X).submatrix id σ := by
    unfold M
    rw [fromRows_map, hx₀]
    -- Both sides have entries `(y I^∨) i (σ j)` and `X i (σ j)` by definition.
    ext (i | i) j <;> rfl
  have hMK : M.map Subtype.val * fr.K.submatrix σ id = 0 := by
    rw [hM, submatrix_mul_equiv _ _ _ σ, fromRows_mul, Matrix.mul_assoc, fr.dualI_mul_K, hX]
    simp
  have hunit : IsUnit (M.map Subtype.val).det := by
    have hmap := hdet.map O.subtype
    rwa [RingHom.map_det] at hmap
  have hK : fr.K = 0 := by
    have hKσ := nonsing_inv_mul_cancel_left (A := M.map Subtype.val) (fr.K.submatrix σ id) hunit
    rw [hMK, Matrix.mul_zero] at hKσ
    apply submatrix_injective σ.surjective Function.surjective_id
    exact hKσ.symm
  simpa only [hK, Matrix.mul_zero, zero_ne_one] using fr.dualK_mul_K

end IsotropicSplitting

/-! ### The plane datum and its constant term -/

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n n' p b m' : Type*} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b]
  [Fintype m'] [DecidableEq m'] [DecidableEq (InfinitePlace E)]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  {D : IsotropicSplitting S'.gram S.gram p} (hD : IsotropicSplitting.IsBaseAdapted S' S D)
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O) (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))

/-- The **plane datum** of a Fock vector `v` of the real coordinates of `Hom(S′, T′)` and an
integral `b × n` matrix `y`: the local datum on `Hom(S′, T′)` with `v` at the real places and the
plane row datum of `y` (the standard row datum of `y` composed with the projection `S′ → S`) above
`A`. -/
def planeDatum : W.spaceOfData (pairSigns t' s') :=
  W.localDatum (pairSigns t' s') hc h (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v

/-- The plane datum is the local datum of `v` and the plane row datum. -/
theorem planeDatum_def :
    W.planeDatum hD hc h σ y χ hχ v =
      W.localDatum (pairSigns t' s') hc h (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v :=
  (rfl)

/-- The plane datum of the Fock vector `0` is `0`. -/
@[simp]
theorem planeDatum_zero :
    W.planeDatum hD hc h σ y χ hχ
      (0 : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) = 0 :=
  W.localDatum_zero_right _ hc h _

/-- The plane datum is additive in the Fock vector. -/
theorem planeDatum_add
    (v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    W.planeDatum hD hc h σ y χ hχ (v + v') =
      W.planeDatum hD hc h σ y χ hχ v + W.planeDatum hD hc h σ y χ hχ v' :=
  W.localDatum_add_right _ hc h _ v v'

/-- The plane datum is homogeneous in the Fock vector. -/
theorem planeDatum_smul (c : ℂ) :
    W.planeDatum hD hc h σ y χ hχ (c • v) = c • W.planeDatum hD hc h σ y χ hχ v :=
  W.localDatum_smul_right _ hc h _ c v

variable (a : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t')] (μ : Measure (adelicUnitaryGroup E t'))
  {j : Eˣ} (hj : star (j : E) = -j)

/-- The **plane constant term** at the Levi point `m(u, g)` of the stabiliser of the isotropic
frame of `D`, for `u ∈ GL_p(𝔸)` and `g ∈ G(s)`: the mean over the unipotent radical of that
stabiliser, modulo its rational points, of the theta integral of `(S′, T′)` at the plane datum,
for the characters `a, a` and the measure `μ`. -/
def planeConstantTerm (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    ℂ :=
  D.constantTerm hj (W.localThetaIntegral a h₄ h₇ hθ μ hc h
    (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v) x

/-- The plane constant term is the constant term along `D` of the theta integral of the local
datum of `v` and the plane row datum. -/
theorem planeConstantTerm_def
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    W.planeConstantTerm hD hc h σ y χ hχ v a h₄ h₇ hθ μ hj x =
      D.constantTerm hj (W.localThetaIntegral a h₄ h₇ hθ μ hc h
        (IsotropicSplitting.planeRowDatum hD h σ y χ hχ) v) x :=
  (rfl)

/-- The plane constant term of the Fock vector `0` is `0`. -/
@[simp]
theorem planeConstantTerm_zero
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    W.planeConstantTerm hD hc h σ y χ hχ
      (0 : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) a h₄ h₇ hθ μ hj x =
        0 := by
  simp [planeConstantTerm_def]

/-- The plane constant term is homogeneous in the Fock vector. -/
theorem planeConstantTerm_smul (c : ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) :
    W.planeConstantTerm hD hc h σ y χ hχ (c • v) a h₄ h₇ hθ μ hj x =
      c • W.planeConstantTerm hD hc h σ y χ hχ v a h₄ h₇ hθ μ hj x := by
  rw [planeConstantTerm_def, localThetaIntegral_smul_right, IsotropicSplitting.constantTerm_smul,
    planeConstantTerm_def]

end WeilData

end TauCeti
