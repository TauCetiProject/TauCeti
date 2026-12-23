/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.LinearAlgebra.Matrix.FormAdjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors

/-!
# Theta functionals under the flip of a dual pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `V = (J_V, x_V)` and `T = (J_T, x_T)` hermitian
spaces with adelic frames of signs `s` and `s′`, and `c` a unit of `Ô` with `conj c · c = -1`. The
flip (`TauCeti.WeilData.pairFlip`) is `Y ↦ (ε_{s′} Y_∞* ε_s, κ Y_f*)` with `κ = α c conj α⁻¹`, and
`conj κ · κ = -1`.

The **flipped space** `V^♭` has Gram matrix `-J_V` and frame `(x_{V,∞}, conj κ · x_{V,f})`, of signs
`-s`. With this frame the flip carries the rational maps `T → V^♭` onto the rational maps `V → T`:
since `(x_V⁻¹)* ε_s = J_V x_V`, the map `γ` goes to its form adjoint `J_T⁻¹ γ* J_V`. The
transport `D` along the flip therefore carries theta functionals of `Hom(T, V^♭)` to theta
functionals of `Hom(V, T)`, which are unique up to a phase.

## Main definitions

* `TauCeti.WeilData.pairFlipScalar`: the scalar `κ = α c conj α⁻¹`.
* `TauCeti.WeilData.pairFlipSpace`: the flipped space `V^♭ = (-J_V, (x_{V,∞}, conj κ · x_{V,f}))`.

## Main results

* `TauCeti.WeilData.pairFlip_equiv_rationalVectors_vec`: the flip carries the rational vector of
  `γ : T → V^♭` to that of `J_T⁻¹ γ* J_V : V → T`.
* `TauCeti.WeilData.pairFlip_equiv_mem_range_rationalVectors_iff`: the flip carries the lattice of
  rational maps `T → V^♭` onto that of rational maps `V → T`.
* `TauCeti.WeilData.exists_norm_eq_one_apply_pairFlip_map`: `θ^♭(D f) = z θ(f)` for a `z` of
  modulus one.

## Attribution

Adapted from `New.Seesaw.flipSpace` and `New.exists_theta_flipCoords_map_eq_mul` in
`src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the theta functionals are
those fixed by the spaces; here they are arbitrary, for any right-invariant probability measures.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)

/-- The finite part `α c conj α⁻¹` of the flip `x ↦ (1, α c conj α⁻¹) · ε_{s′} x* ε_s`. -/
noncomputable def pairFlipScalar (c : (integralAdeles (𝓞 E) E)ˣ) : 𝔸ᶠ[E] :=
  (W.α : 𝔸ᶠ[E]) * ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star ((W.α⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E])

/-- The scalar of the flip is `α c conj α⁻¹`. -/
theorem pairFlipScalar_def (c : (integralAdeles (𝓞 E) E)ˣ) :
    W.pairFlipScalar c = (W.α : 𝔸ᶠ[E]) * ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) *
      star ((W.α⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) :=
  (rfl)

include hc in
/-- The scalar `κ = α c conj α⁻¹` of the flip satisfies `conj κ · κ = -1`. -/
theorem star_pairFlipScalar_mul_self :
    star (W.pairFlipScalar c) * W.pairFlipScalar c = -1 := by
  have hα : (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) = 1 := W.α.mul_inv
  have hα' := congrArg star hα
  rw [star_mul', star_one] at hα'
  rw [pairFlipScalar_def, star_mul', star_mul', star_star]
  linear_combination coe_star_mul_self_eq_neg_one hc +
    star ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) *
      (star (W.α : 𝔸ᶠ[E]) * star ((W.α⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) * hα + hα')

/-- The **flipped space** `V^♭ = (-J, (x_∞, conj κ · x_f))` of a hermitian space `V = (J, x)` with
an adelic frame of signs `s`, for the scalar `κ = α c conj α⁻¹` of the flip: a negative of `V`
whose finite frame is such that the flip carries the rational maps `T → V^♭` onto the rational
maps `V → T`. -/
noncomputable def pairFlipSpace (V : FramedHermitianSpace E s) : FramedHermitianSpace E (-s) :=
  V.neg (c := star (W.pairFlipScalar c))
    (by rw [star_star, mul_comm, W.star_pairFlipScalar_mul_self hc])

/-- The Gram matrix of the flipped space is `-J`. -/
@[simp]
theorem gram_pairFlipSpace (V : FramedHermitianSpace E s) :
    (W.pairFlipSpace hc V).gram = -V.gram :=
  V.gram_neg _

/-- The archimedean frame of the flipped space is that of `V`. -/
@[simp]
theorem frame_fst_pairFlipSpace (V : FramedHermitianSpace E s) :
    (W.pairFlipSpace hc V).frame.1 = V.frame.1 :=
  V.frame_fst_neg _

/-- The finite frame of the flipped space is `conj κ · x_f`, for `κ = α c conj α⁻¹`. -/
@[simp]
theorem val_frame_snd_pairFlipSpace (V : FramedHermitianSpace E s) :
    ((W.pairFlipSpace hc V).frame.2 : Matrix n n 𝔸ᶠ[E]) =
      star (W.pairFlipScalar c) • (V.frame.2 : Matrix n n 𝔸ᶠ[E]) :=
  V.val_frame_snd_neg _

variable [DecidableEq (InfinitePlace E)] (V : FramedHermitianSpace E s)
  (T : FramedHermitianSpace E s')

/-- **The flip on rational maps**: the flip carries the rational vector of `γ ∈ Hom(T, V^♭)` to
that of the form adjoint `J_T⁻¹ γ* J_V ∈ Hom(V, T)`. -/
theorem pairFlip_equiv_rationalVectors_vec (γ : Matrix n n' E) :
    (W.pairFlip hc s s').equiv ((T.hom (W.pairFlipSpace hc V)).rationalVectors (vec γᵀ)) =
      (V.hom T).rationalVectors (vec (formAdjoint T.gram V.gram γ)ᵀ) := by
  rw [formAdjoint_def, FramedHermitianSpace.rationalVectors_hom,
    FramedHermitianSpace.rationalVectors_hom, pairFlip_equiv_adelicUncurry]
  simp only [← coe_units_inv]
  congr 1
  refine Prod.ext ?_ ?_
  · -- `ε_{s′} x_T* = x_T⁻¹ J_T⁻¹` and `(x_V⁻¹)* ε_s = J_V x_V`.
    have hT : diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) *
        (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E))ᴴ =
          ((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _) := by
      rw [← T.inv_frame_fst_mul_inv_gram_map_mul_inv_star, ← star_eq_conjTranspose, coe_units_inv,
        nonsing_inv_mul_cancel_right _ _
          ((isUnit_iff_isUnit_det _).1 T.frame.1.isUnit.star)]
    have hV := V.star_inv_frame_fst_mul_diagonal
    rw [star_eq_conjTranspose] at hV
    simp only [Matrix.map_mul, conjTranspose_mul, frame_fst_pairFlipSpace,
      conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    simp only [← Matrix.mul_assoc, hT]
    simp only [Matrix.mul_assoc, hV]
  · -- `x_T* = x_T⁻¹ J_T⁻¹` and `(y⁻¹)* = -J_V y` for the finite frame `y = conj κ · x_V` of `V^♭`,
    -- and `κ · conj κ = -1`.
    have hT : (T.frame.2 : Matrix n' n' 𝔸ᶠ[E])ᴴ =
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _) := by
      rw [← Matrix.one_mul (_ᴴ), ← T.inv_frame_snd_mul_inv_gram_map_mul_inv_star,
        ← star_eq_conjTranspose, coe_units_inv, nonsing_inv_mul_cancel_right _ _
          ((isUnit_iff_isUnit_det _).1 T.frame.2.isUnit.star)]
    have hV := (W.pairFlipSpace hc V).star_inv_frame_snd
    rw [star_eq_conjTranspose, gram_pairFlipSpace, val_frame_snd_pairFlipSpace,
      Matrix.map_neg _ (map_neg _)] at hV
    simp only [Matrix.map_mul, conjTranspose_mul, hT, hV, ← pairFlipScalar_def,
      conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    simp only [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, smul_smul,
      mul_comm (W.pairFlipScalar c), W.star_pairFlipScalar_mul_self hc, neg_smul, one_smul,
      neg_neg, Matrix.mul_assoc]

/-- The flip carries the lattice of rational maps `T → V^♭` onto that of rational maps `V → T`. -/
theorem pairFlip_equiv_mem_range_rationalVectors_iff
    (x : (n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) :
    (W.pairFlip hc s s').equiv x ∈ (V.hom T).rationalVectors.range ↔
      x ∈ (T.hom (W.pairFlipSpace hc V)).rationalVectors.range := by
  have hV := (isUnit_iff_isUnit_det _).1 V.isUnit_gram
  have hT := (isUnit_iff_isUnit_det _).1 T.isUnit_gram
  constructor
  · rintro ⟨γ, hγ⟩
    -- `γ` is the form adjoint of its own form adjoint.
    refine ⟨vec (formAdjoint V.gram T.gram (of fun i j ↦ γ (i, j)))ᵀ,
      (W.pairFlip hc s s').equiv.injective ?_⟩
    rw [pairFlip_equiv_rationalVectors_vec, ← hγ,
      formAdjoint_formAdjoint V.isHermitian_gram T.isHermitian_gram hV hT]
    -- the vector of the matrix `(i, j) ↦ γ (i, j)` is `γ` itself
    rfl
  · rintro ⟨γ, rfl⟩
    exact ⟨_, (W.pairFlip_equiv_rationalVectors_vec hc V T (of fun i j ↦ γ (i, j))).symm⟩

/-- **Theta functionals under the flip**: for theta functionals `θ` of `Hom(V, T)` and `θ^♭` of
`Hom(T, V^♭)`, for right-invariant probability measures `ν`, `ν′` on the quotients, there is `z`
of modulus one with `θ^♭(D f) = z θ(f)` for every datum `f` on `Hom(V, T)`, where `D` is the
transport along the flip. -/
theorem exists_norm_eq_one_apply_pairFlip_map
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom (W.pairFlipSpace hc V)).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom (W.pairFlipSpace hc V)).rationalVectors ν' θ') :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f, θ' ((W.pairFlip hc s s').map f) = z * θ f := by
  set D := W.pairFlip hc s s'
  have h : IsThetaFunctional (V.hom T).rationalVectors ν (θ'.comp D.map) :=
    D.isThetaFunctional_comp_map (fun γ ↦ by
      rw [← W.pairFlip_equiv_mem_range_rationalVectors_iff hc V T]
      exact ⟨γ, (D.equiv.apply_symm_apply _).symm⟩) hθ' ν
    -- `σ` is the identity and `θ'.comp D.map` is `f ↦ θ' (D.map f)` by definition
    fun _ ↦ rfl
  obtain ⟨z, hz, hθz⟩ :=
    (hθ.isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors _)).1 h
  exact ⟨z, hz, fun f ↦ by simpa using DFunLike.congr_fun hθz f⟩

end WeilData

end TauCeti
