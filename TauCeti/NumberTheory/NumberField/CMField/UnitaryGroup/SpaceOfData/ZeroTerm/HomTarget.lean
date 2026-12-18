/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Rational
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi

/-!
# The target group and the matrix slices

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V` of signs `s` on `n`
over `V₀` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a framed hermitian space
of signs `s′` on `n′`. The pair `G(s) × G(s′)` acts on the adelic `n′ × n` matrices by
`Y ↦ h Y g⁻¹` (`TauCeti.adelicUnitaryGroup.onHom`), and so on the data of `Hom(V, T)` through the
adelic Weil representation, and through the Weil representation `ω_{a,b}` of the pair
(`TauCeti.WeilData.pairWeilRep`). A point `h` of the target group `G(s′)` maps the frame `k` of the
induced splitting of `Hom(V, T)` (`TauCeti.IsotropicSplitting.homSource`) to itself, by
`h ⊗ 1` in the coordinates `J_T x_T`, and fixes its core. By main's parabolic law for the zero
term, it therefore transforms the matrix slices `f[X]` (`TauCeti.IsotropicSplitting.homSlice`) by

`(ω_{a,b}(1, h) f)[X] = χ_𝔸(det h)^{-|p|} · ω_{a,b}(1, h)(f[h⁻¹ X])`,

where `χ_𝔸 = υ |·|^{−1/2}` is the adelic character of the Weil data
(`TauCeti.WeilData.adelicChar`) and `det h` the norm-one idele of `h`. For a rational point `γ` of
`G(s′)` the idele `det γ` is principal, so the character is trivial.

## Main results

* `TauCeti.adelicUnitaryGroup.onHom_smul_adelicUncurry`: `onHom (g, h)` acts on adelic matrices
  by `Y ↦ h Y g⁻¹`.
* `TauCeti.IsotropicSplitting.onHom_one_smul_homSource_kVec`,
  `TauCeti.IsotropicSplitting.onHom_one_smul_homSource_coreVec`: `(1, h)` maps
  `k (J_T x_T Z)` to `k (J_T x_T (h Z))` and the core vector `ι w` to `ι (h w)`.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_dataWeilRep_onHom_one`: the law of the zero term
  of the induced splitting under `(1, h)`.
* `TauCeti.IsotropicSplitting.homSlice_dataWeilRep_onHom_one`,
  `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one`: the law of the matrix slices under
  `(1, h)`, for the adelic Weil representation and for `ω_{a,b}`.
* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one_of_mem_rationalPoints`:
  `(ω_{a,b}(1, γ) f)[X] = ω_{a,b}(1, γ)(f[γ⁻¹ X])` for `γ ∈ Γ_T`.

## References

Adapted from `New.Space.Splitting.homSlice_levi` and
`New.Space.Splitting.homSource_zeroTerm_pairWeil` in `src/Lib/Weil/DualPair/MixedModel.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source treats a Levi element `m(a, g₀)`
of the source group together with `h`, and shifts the character `a` by `υ^{|p|}`; here the source
point is `1`, the characters are unchanged and the factor `χ_𝔸(det h)^{-|p|}` is explicit. The
proof goes through main's `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_of_smul_kVec`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- On the adelic vectors of adelic `n′ × n` matrices, `onHom (g, h)` acts by `Y ↦ h Y g⁻¹`. -/
theorem onHom_smul_adelicUncurry (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    onHom E s s' p • adelicUncurry E n' n Y =
      adelicUncurry E n' n
        (((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Y.1 *
            (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _),
          ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Y.2 *
            (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)) := by
  rw [smul_eq_mulVec, coe_onHom_fst, coe_onHom_snd]
  have h := adelicMulVec_kronecker_adelicUncurry
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ Y
  rwa [transpose_transpose, transpose_transpose, Prod.adelicMulVec_apply] at h

end adelicUnitaryGroup

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

/-- **The target group on the frame `k` of the induced splitting**: for `h ∈ G(s′)`, the pair
`(1, h)` maps the vector `k (J_T x_T Z)` of the induced splitting of `Hom(V, T)` to
`k (J_T x_T (h Z))`, for adelic `n′ × p` matrices `Z`. -/
theorem onHom_one_smul_homSource_kVec (h : adelicUnitaryGroup E s')
    (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.onHom E s s' (1, h) • (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Z.1),
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Z.2))) := by
  have h_kVec := homSource_kVec D T
    (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Z.1,
      ((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Z.2)
  -- Reduce the projections of the pair in `h_kVec`.
  simp only at h_kVec
  rw [homSource_kVec, adelicUnitaryGroup.onHom_smul_adelicUncurry, h_kVec]
  simp [Matrix.mul_assoc]

/-- **The target group on the core of the induced splitting**: for `h ∈ G(s′)`, the pair `(1, h)`
maps the core vector `ι w` of the induced splitting of `Hom(V, T)` to `ι (h w)`, where `h` acts on
`Hom(V₀, T)` by `(1, h)`. -/
theorem onHom_one_smul_homSource_coreVec (h : adelicUnitaryGroup E s')
    (w : (n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) :
    adelicUnitaryGroup.onHom E s s' (1, h) • (D.homSource T).coreVec w =
      (D.homSource T).coreVec (adelicUnitaryGroup.onHom E s₀ s' (1, h) • w) := by
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n' n₀).surjective w
  rw [homSource_coreVec, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    adelicUnitaryGroup.onHom_smul_adelicUncurry, homSource_coreVec]
  simp [Matrix.mul_assoc]

include hθ hθ₀ in
/-- **The zero term under the target group**: for `h ∈ G(s′)`, the zero term `ev` of the induced
splitting of `Hom(V, T)` satisfies `ev(ω(1, h) f) = χ_𝔸(det h)^{-|p|} · ω(1, h) ev(f)`, where `ω`
is the adelic Weil representation of `Hom(V, T)`, resp. `Hom(V₀, T)`, at `x ↦ h x`,
`χ_𝔸 = υ |·|^{−1/2}` is the adelic character of the Weil data and `det h` the norm-one idele of
`h`. Here `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of
`Hom(V₀, T)` for a finite right-invariant measure on its core quotient, `μ` is a right-invariant
measure on `𝔸^{n′ × p} / E^{n′ × p}` and `E` contains primitive fourth and seventh roots of
unity. -/
theorem zeroTerm_homSource_dataWeilRep_onHom_one (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.homSource T).zeroTerm W μ θ θ₀
        (W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (1, h)) f) =
      (W.adelicChar ((adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p) :
          ℂ)⁻¹ •
        W.dataWeilRep (pairSigns s' s₀) h₄ h₇ (adelicUnitaryGroup.onHom E s₀ s' (1, h))
          ((D.homSource T).zeroTerm W μ θ θ₀ f) := by
  -- With `P = J_T x_T`, the pair `(1, h)` maps `k b` to `k ((P h P⁻¹ ⊗ 1) b)` and fixes the core.
  set J₁ : GL n' (InfiniteAdeleRing E) := GeneralLinearGroup.map (algebraMap E _) T.isUnit_gram.unit
  set J₂ : GL n' 𝔸ᶠ[E] := GeneralLinearGroup.map (algebraMap E _) T.isUnit_gram.unit
  set h' := (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E])
  set a : GL (n' × p) (InfiniteAdeleRing E) × GL (n' × p) 𝔸ᶠ[E] :=
    (GeneralLinearGroup.kroneckerHom ((J₁ * T.frame.1) * h'.1 * (J₁ * T.frame.1)⁻¹, 1),
      GeneralLinearGroup.kroneckerHom ((J₂ * T.frame.2) * h'.2 * (J₂ * T.frame.2)⁻¹, 1))
  have hk : ∀ v, adelicUnitaryGroup.onHom E s s' (1, h) • (D.homSource T).kVec v =
      (D.homSource T).kVec (Prod.adelicMulVec ((a.1 : Matrix (n' × p) (n' × p) _),
        (a.2 : Matrix (n' × p) (n' × p) _)) v) := by
    intro v
    obtain ⟨Y, rfl⟩ := (adelicUncurry E n' p).surjective v
    set Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E] :=
      ((((J₁ * T.frame.1)⁻¹ : GL n' _) : Matrix n' n' _) * Y.1,
        (((J₂ * T.frame.2)⁻¹ : GL n' _) : Matrix n' n' _) * Y.2)
    have hY : Y = (((J₁ * T.frame.1 : GL n' _) : Matrix n' n' _) * Z.1,
        ((J₂ * T.frame.2 : GL n' _) : Matrix n' n' _) * Z.2) := by
      simp only [Z, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    -- `(P B P⁻¹) (P Z) = P (B Z)`.
    have h_conj {R : Type} [CommRing R] (P B : GL n' R) (Z : Matrix n' p R) :
        ((P * B * P⁻¹ : GL n' R) : Matrix n' n' R) * ((P : Matrix n' n' R) * Z) =
          (P : Matrix n' n' R) * ((B : Matrix n' n' R) * Z) := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ Z, Units.inv_mul, Matrix.one_mul]
    rw [hY, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_kroneckerHom,
      adelicMulVec_kronecker_adelicUncurry]
    simp only [Units.val_one, transpose_one, Matrix.mul_one, h_conj]
    -- `P = J_T x_T` as matrices.
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, IsUnit.unit_spec, J₁, J₂]
    exact onHom_one_smul_homSource_kVec D T h Z
  have hdet : IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2) =
        (adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p := by
    have h_det_conj {R : Type} [CommRing R] (A B : GL n' R) :
        GeneralLinearGroup.det (GeneralLinearGroup.kroneckerHom (A * B * A⁻¹, (1 : GL p R))) =
          GeneralLinearGroup.det B ^ Fintype.card p := by
      ext
      rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom, det_kronecker,
        Units.val_one, det_one, one_pow, mul_one, ← GeneralLinearGroup.val_det_apply, map_mul,
        map_mul, map_inv, mul_inv_cancel_comm, Units.val_pow_eq_pow_val]
    simp only [a]
    rw [h_det_conj, h_det_conj, adelicUnitaryGroup.coe_det, mul_pow, map_pow, map_pow]
  rw [(D.homSource T).zeroTerm_dataWeilRep_of_smul_kVec W μ hθ h₄ h₇ hθ₀ hk
      fun w ↦ ⟨0, by rw [map_zero, add_zero, onHom_one_smul_homSource_coreVec]⟩,
    ← QuotientGroup.mk_mul, hdet, QuotientGroup.mk_pow]

include hθ hθ₀ in
/-- **The matrix slices under the target group**: for `h ∈ G(s′)` and an adelic `n′ × p` matrix
`X`, `(ω(1, h) f)[X] = χ_𝔸(det h)^{-|p|} · ω(1, h)(f[h⁻¹ X])`, where `ω` is the adelic Weil
representation of `Hom(V, T)`, resp. `Hom(V₀, T)`, at `x ↦ h x`, `χ_𝔸 = υ |·|^{−1/2}` is the
adelic character of the Weil data and `det h` the norm-one idele of `h`. The hypotheses on `θ`,
`θ₀`, `μ` and `E` are those of
`TauCeti.IsotropicSplitting.zeroTerm_homSource_dataWeilRep_onHom_one`. -/
theorem homSlice_dataWeilRep_onHom_one (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X
        (W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (1, h)) f) =
      (W.adelicChar ((adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p) :
          ℂ)⁻¹ •
        W.dataWeilRep (pairSigns s' s₀) h₄ h₇ (adelicUnitaryGroup.onHom E s₀ s' (1, h))
          (D.homSlice T W μ θ θ₀
            ((((h⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 :
                Matrix n' n' _) * X.1,
              (((h⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 :
                Matrix n' n' _) * X.2) f) := by
  rw [homSlice_apply, homSlice_apply,
    ← zeroTerm_homSource_dataWeilRep_onHom_one D T W μ hθ h₄ h₇ hθ₀,
    dataWeilRep_dataHeisenbergRep, adelicUnitaryGroup.onHom_smul_adelicUncurry]
  congr 3
  -- `h (h⁻¹ X) = X`.
  simp [← Matrix.mul_assoc]

variable (a b : normOneAutomorphicCharacters E)

include hθ hθ₀ in
/-- **The matrix slices under the target group, for the pair**: for `h ∈ G(s′)` and an adelic
`n′ × p` matrix `X`, `(ω_{a,b}(1, h) f)[X] = χ_𝔸(det h)^{-|p|} · ω_{a,b}(1, h)(f[h⁻¹ X])`, where
`ω_{a,b}` is the Weil representation of the pair on `Hom(V, T)`, resp. `Hom(V₀, T)`,
`χ_𝔸 = υ |·|^{−1/2}` is the adelic character of the Weil data and `det h` the norm-one idele of
`h`. The hypotheses on `θ`, `θ₀`, `μ` and `E` are those of
`TauCeti.IsotropicSplitting.zeroTerm_homSource_dataWeilRep_onHom_one`. -/
theorem homSlice_pairWeilRep_one (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇ (1, h) f) =
      (W.adelicChar ((adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p) :
          ℂ)⁻¹ •
        W.pairWeilRep s₀ s' a b h₄ h₇ (1, h)
          (D.homSlice T W μ θ θ₀
            ((((h⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 :
                Matrix n' n' _) * X.1,
              (((h⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 :
                Matrix n' n' _) * X.2) f) := by
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smul,
    homSlice_dataWeilRep_onHom_one D T W μ hθ h₄ h₇ hθ₀, smul_comm]
  simp only [pairCharacter_apply, map_one]

include hθ hθ₀ in
/-- **Rational points of the target group act on the matrix slices by substitution**: for
`γ ∈ Γ_T` and an adelic `n′ × p` matrix `X`, `(ω_{a,b}(1, γ) f)[X] = ω_{a,b}(1, γ)(f[γ⁻¹ X])`.
The hypotheses on `θ`, `θ₀`, `μ` and `E` are those of
`TauCeti.IsotropicSplitting.zeroTerm_homSource_dataWeilRep_onHom_one`. -/
theorem homSlice_pairWeilRep_one_of_mem_rationalPoints {γ : adelicUnitaryGroup E s'}
    (hγ : γ ∈ T.rationalPoints) (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇ (1, γ) f) =
      W.pairWeilRep s₀ s' a b h₄ h₇ (1, γ)
        (D.homSlice T W μ θ θ₀
          ((((γ⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 :
              Matrix n' n' _) * X.1,
            (((γ⁻¹ : adelicUnitaryGroup E s') : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 :
              Matrix n' n' _) * X.2) f) := by
  have h_one : ((adelicUnitaryGroup.det E s' γ : IdeleGroup (𝓞 E) E) : IdeleClassGroup (𝓞 E) E) =
      1 :=
    (QuotientGroup.eq_one_iff _).2
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ)
  rw [homSlice_pairWeilRep_one D T W μ hθ h₄ h₇ hθ₀, h_one, one_pow, map_one, Units.val_one,
    inv_one, one_smul]

end IsotropicSplitting

end TauCeti
