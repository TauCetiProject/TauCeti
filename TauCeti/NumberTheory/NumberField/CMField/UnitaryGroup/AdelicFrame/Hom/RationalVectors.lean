/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FormAdjoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport

/-!
# Rational maps in the adelic points of a space of maps

Let `S` and `T` be hermitian spaces with adelic frames `x_S` and `x_T` over a CM field `E`. The
adelic points of `Hom(S, T)` are the pairs of matrices `X` over the infinite and the finite adeles.
In frame coordinates `X` is `x_T X x_S⁻¹`, so the rational vector of a matrix `B` over `E` is
`x_T⁻¹ B x_S`, and adelic isometries `g` of `S` and `h` of `T` carry it to the point with frame
coordinates `h B g⁻¹`, for `g` and `h` read in rational coordinates.

Let `B†` be the adjoint of `B` for the forms of `S` and `T` (`Matrix.formAdjoint`), let `t ∈ E` be
skew-adjoint, and let `ψ` be the standard character of the adeles. The adelic Heisenberg datum of
`Hom(S, T)` pairs `X` with the rational vector of `B` to `ψ(t tr(B† A))`, for `A` the frame
coordinates of `X`. In particular the pairing of the image of `B` under `(g, h)` with `C` is
`ψ(t tr(C† h B g⁻¹))`.

## Main results

* `TauCeti.FramedHermitianSpace.frameCoords_hom_adelicUncurry`,
  `TauCeti.FramedHermitianSpace.rationalVectors_hom`: the frame coordinates of an adelic matrix, and
  the rational vector of a matrix over `E`.
* `TauCeti.FramedHermitianSpace.frameCoords_onHom_smul_rationalVectors`: the frame coordinates of
  the image of a rational map under a pair of adelic isometries.
* `TauCeti.FramedHermitianSpace.mapsTo_onHom_smul_rationalVectors_hom`: if `k` and `k′` carry the
  rational vectors of `S` and `T` into those of `S₁` and `T₁`, then `(k, k′)` carries the rational
  maps of `Hom(S, T)` into those of `Hom(S₁, T₁)`.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicUncurry_rationalVectors`: the adelic
  Heisenberg datum of an adelic matrix and a rational one.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_onHom_smul_rationalVectors`: the datum of the
  image of a rational map under a pair of adelic isometries and a rational map.

## References

Adapted from `New.Seesaw.x_inv_mulVec_matrixToVec` and the trace computations in
`New.Grading.IsEquivariant.unipotent_mul_constTerm` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField TauCeti.GlobalNumberFields
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- **The frame coordinates of an adelic matrix** `X`, read as a vector of `Hom(S, T)`, are the
entries of `x_T X x_S⁻¹`. -/
theorem frameCoords_hom_adelicUncurry
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) (r : n' × n) :
    (S.hom T).frameCoords (adelicUncurry E n' n X) r =
      (((T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) * X.1 *
          (S.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ : Matrix n' n _) r.1 r.2,
        ((T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) * X.2 *
          (S.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ : Matrix n' n _) r.1 r.2) := by
  simp only [frameCoords_apply, adelicUncurry_apply, coe_frame_fst_hom, coe_frame_snd_hom,
    kronecker_mulVec_vec, ← transpose_mul, vec, transpose_apply, coe_units_inv,
    Matrix.mul_assoc]

/-- **The rational vectors of `Hom(S, T)`**: that of a rational matrix `B` is the adelic matrix
`x_T⁻¹ B x_S`. -/
theorem rationalVectors_hom (B : Matrix n' n E) :
    (S.hom T).rationalVectors (vec Bᵀ) = adelicUncurry E n' n
      ((T.frame.1 : Matrix n' n' (InfiniteAdeleRing E))⁻¹ * B.map (algebraMap E _) *
          (S.frame.1 : Matrix n n (InfiniteAdeleRing E)),
        (T.frame.2 : Matrix n' n' 𝔸ᶠ[E])⁻¹ * B.map (algebraMap E _) *
          (S.frame.2 : Matrix n n 𝔸ᶠ[E])) := by
  refine (S.hom T).frameCoords.injective (funext fun r ↦ ?_)
  rw [frameCoords_rationalVectors, frameCoords_hom_adelicUncurry]
  refine Prod.ext ?_ ?_ <;>
  simp [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _),
    AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def]

/-- **The action of isometries on a rational map in frame coordinates**: the image of the
rational vector `x_T⁻¹ B x_S` of `B` under `(g, h)`, acting as `X ↦ h X g⁻¹`, has frame coordinates
`h B g⁻¹`, for `g` and `h` read in rational coordinates. -/
theorem frameCoords_onHom_smul_rationalVectors (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') (B : Matrix n' n E) (r : n' × n) :
    (S.hom T).frameCoords (adelicUnitaryGroup.onHom E s s' (g, h) •
        (S.hom T).rationalVectors (vec Bᵀ)) r =
      (((T.rationalCoords h).1 * B.map (algebraMap E (InfiniteAdeleRing E)) *
          (S.rationalCoords g⁻¹).1 : Matrix n' n (InfiniteAdeleRing E)) r.1 r.2,
        ((T.rationalCoords h).2 * B.map (algebraMap E 𝔸ᶠ[E]) *
          (S.rationalCoords g⁻¹).2 : Matrix n' n 𝔸ᶠ[E]) r.1 r.2) := by
  rw [rationalVectors_hom, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    frameCoords_hom_adelicUncurry]
  simp only [rationalCoords_fst, rationalCoords_snd, Matrix.mul_assoc, Subgroup.coe_inv,
    Prod.fst_inv, Prod.snd_inv]

omit [NumberField E] [IsCMField E] in
/-- If the frames of `S` and `T` are conjugated by rational matrices `a` and `a′` in one component,
the frame of `Hom(S, T)` is conjugated there by `a′ ⊗ (a⁻¹)ᵀ`. -/
private theorem kroneckerHom_mul_kroneckerHom_mul_inv_eq_map {R : Type*} [CommRing R]
    (f : E →+* R) {x x₁ κ : GL n R} {y y₁ κ' : GL n' R} {a : GL n E} {a' : GL n' E}
    (h : x₁ * κ * x⁻¹ = GeneralLinearGroup.map f a)
    (h' : y₁ * κ' * y⁻¹ = GeneralLinearGroup.map f a') :
    GeneralLinearGroup.kroneckerHom (y₁, GeneralLinearGroup.inverseTranspose x₁) *
        GeneralLinearGroup.kroneckerHom (κ', GeneralLinearGroup.inverseTranspose κ) *
        (GeneralLinearGroup.kroneckerHom (y, GeneralLinearGroup.inverseTranspose x))⁻¹ =
      GeneralLinearGroup.map f
        (GeneralLinearGroup.kroneckerHom (a', GeneralLinearGroup.inverseTranspose a)) := by
  rw [← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_inv,
    ← map_mul, ← map_mul, h, h']
  ext i j
  simp [GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose, ← map_inv]

/-- **Transport of rational maps**: if `k ∈ G(s)` carries `Λ_S` into `Λ_{S₁}` and `k′ ∈ G(s′)`
carries `Λ_T` into `Λ_{T₁}`, then `(k, k′)`, acting by `X ↦ k′ X k⁻¹`, carries `Λ_{Hom(S, T)}`
into `Λ_{Hom(S₁, T₁)}`. -/
theorem mapsTo_onHom_smul_rationalVectors_hom {S₁ : FramedHermitianSpace E s}
    {T₁ : FramedHermitianSpace E s'} {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (S.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      S₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E s'}
    (hk' : Set.MapsTo (k' • ·)
      (T.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      T₁.rationalVectors.range) :
    Set.MapsTo (adelicUnitaryGroup.onHom E s s' (k, k') • ·)
      ((S.hom T).rationalVectors.range :
        Set ((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])))
      (S₁.hom T₁).rationalVectors.range := by
  obtain ⟨a, -, ha₁, ha₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hk
  obtain ⟨a', -, ha'₁, ha'₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hk'
  rintro _ ⟨γ, rfl⟩
  refine ⟨_, (smul_rationalVectors_of_frame_mul
    (a := GeneralLinearGroup.kroneckerHom (a', GeneralLinearGroup.inverseTranspose a)) ?_ ?_
      γ).symm⟩
  · rw [frame_hom, frame_hom, adelicUnitaryGroup.coe_onHom]
    exact kroneckerHom_mul_kroneckerHom_mul_inv_eq_map _ ha₁ ha'₁
  · rw [frame_hom, frame_hom, adelicUnitaryGroup.coe_onHom]
    exact kroneckerHom_mul_kroneckerHom_mul_inv_eq_map _ ha₂ ha'₂

variable (t : E) (ht : t ∈ skewAdjoint E)

/-- **The adelic datum of an adelic matrix and a rational one**: the datum of `X` and the rational
vector of `B` is `ψ(t tr(B† A))`, for `A = x_T X x_S⁻¹` the frame coordinates of `X` and `B†` the
adjoint of `B` for the forms of `S` and `T`. -/
theorem adelicHeisenbergDatum_adelicUncurry_rationalVectors
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) (B : Matrix n' n E) :
    adelicHeisenbergDatum (n' × n) t ht (pairSigns s' s) (adelicUncurry E n' n X)
        ((S.hom T).rationalVectors (vec Bᵀ)) =
      adeleAddChar E (matrixProdTracePairing (t • formAdjoint S.gram T.gram B)
        ((T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) * X.1 *
            (S.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹,
          (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) * X.2 * (S.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹)) := by
  have h_adjoint (r : n' × n) :
      (star (vec Bᵀ) ᵥ* (S.hom T).gram) r = formAdjoint S.gram T.gram B r.2 r.1 := by
    rw [gram_hom, star_vec, vec_vecMul_kronecker, transpose_transpose, formAdjoint_def, vec,
      conjTranspose]
  have h_trace {R : Type _} [CommRing R] [Algebra E R] (A : Matrix n' n R) :
      ((t • formAdjoint S.gram T.gram B).map (algebraMap E R) * A).trace =
        ∑ r : n' × n, algebraMap E R (t * formAdjoint S.gram T.gram B r.2 r.1) * A r.1 r.2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [adelicHeisenbergDatum_rationalVectors, matrixProdTracePairing_apply, h_trace, h_trace]
  congr 2
  refine Prod.ext ?_ ?_ <;>
  simp only [h_adjoint, AdeleRing.fst_sum, AdeleRing.snd_sum, AdeleRing.fst_mul, AdeleRing.snd_mul,
    AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def, frameCoords_hom_adelicUncurry]

/-- **The adelic datum of the image of a rational map under isometries**: for matrices `B` and `C`
over `E` and adelic isometries `g` of `S` and `h` of `T`, the datum of the image of `B` under
`(g, h)` and of `C` is `ψ(t tr(C† h B g⁻¹))`, for `g` and `h` read in rational coordinates. -/
theorem adelicHeisenbergDatum_onHom_smul_rationalVectors (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') (B C : Matrix n' n E) :
    adelicHeisenbergDatum (n' × n) t ht (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' (g, h) • (S.hom T).rationalVectors (vec Bᵀ))
        ((S.hom T).rationalVectors (vec Cᵀ)) =
      adeleAddChar E (matrixProdTracePairing (t • formAdjoint S.gram T.gram C)
        ((T.rationalCoords h).1 * B.map (algebraMap E _) * (S.rationalCoords g⁻¹).1,
          (T.rationalCoords h).2 * B.map (algebraMap E _) * (S.rationalCoords g⁻¹).2)) := by
  rw [rationalVectors_hom _ _ B, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    adelicHeisenbergDatum_adelicUncurry_rationalVectors]
  simp only [rationalCoords_fst, rationalCoords_snd, Matrix.mul_assoc, Subgroup.coe_inv,
    Prod.fst_inv, Prod.snd_inv]

end TauCeti.FramedHermitianSpace
