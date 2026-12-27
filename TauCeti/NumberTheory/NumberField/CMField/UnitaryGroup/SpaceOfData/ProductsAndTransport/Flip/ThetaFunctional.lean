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
flip (`TauCeti.WeilData.pairFlip`) is `Y ↦ (ε_{s′} Y_∞* ε_s, κ Y_f*)` with `κ = α c conj α⁻¹`
(`TauCeti.WeilData.pairFlipScalar`), and `conj κ · κ = -1`.

The **flipped space** `V^♭` has Gram matrix `-J_V` and frame `(x_{V,∞}, conj κ · x_{V,f})`, of signs
`-s`. With this frame the flip carries the rational maps `T → V^♭` onto the rational maps `V → T`:
since `(x_V⁻¹)* ε_s = J_V x_V`, the map `γ` goes to its form adjoint `J_T⁻¹ γ* J_V`. The
transport `D` along the flip therefore carries theta functionals of `Hom(T, V^♭)` to theta
functionals of `Hom(V, T)`, which are unique up to a phase.

## Main definitions

* `TauCeti.WeilData.pairFlipSpace`: the flipped space `V^♭ = (-J_V, (x_{V,∞}, conj κ · x_{V,f}))`.

## Main results

* `TauCeti.WeilData.negEquiv_mem_rationalPoints_pairFlipSpace_iff`: `V` and `V^♭` have the same
  rational points, under the isomorphism `G(s) ≃ G(-s)` keeping the matrices.
* `TauCeti.WeilData.pairFlip_equiv_frameCoords`,
  `TauCeti.WeilData.pairFlip_equiv_formAdjoint_frameCoords`: the flip on adelic matrices in frame
  coordinates takes `Y : T → V^♭` to its form adjoint `Y† : V → T` and `w† : T → V^♭` to
  `w : V → T`.
* `TauCeti.WeilData.pairFlip_equiv_rationalVectors_vec`: the flip carries the rational vector of
  `γ : T → V^♭` to that of `J_T⁻¹ γ* J_V : V → T`.
* `TauCeti.WeilData.pairFlip_equiv_mem_range_rationalVectors_iff`: the flip carries the lattice of
  rational maps `T → V^♭` onto that of rational maps `V → T`.
* `TauCeti.WeilData.exists_norm_eq_one_apply_pairFlip_map`: `θ^♭(D f) = z θ(f)` for a `z` of
  modulus one.
* `TauCeti.WeilData.exists_ne_zero_apply_pairFlip_map`: `θ^♭(D f) = d θ(f)` with `d ≠ 0`, for theta
  functionals of any measures on the quotients.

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

/-- The **flipped space** `V^♭ = (-J, (x_∞, conj κ · x_f))` of a hermitian space `V = (J, x)` with
an adelic frame of signs `s`, for the scalar `κ = α c conj α⁻¹` of the flip: a negative of `V`
whose finite frame is such that the flip carries the rational maps `T → V^♭` onto the rational
maps `V → T`. -/
noncomputable def pairFlipSpace (V : FramedHermitianSpace E s) : FramedHermitianSpace E (-s) :=
  V.neg (c := star (W.pairFlipScalar c))
    (by rw [star_star, mul_comm, W.star_pairFlipScalar_mul_self hc])

/-- The flipped space is the negative of `V` for the scalar `conj κ`, with `κ = α c conj α⁻¹`. -/
theorem pairFlipSpace_def (V : FramedHermitianSpace E s) :
    W.pairFlipSpace hc V = V.neg (c := star (W.pairFlipScalar c))
      (by rw [star_star, mul_comm, W.star_pairFlipScalar_mul_self hc]) :=
  (rfl)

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

/-- **`V` and `V^♭` have the same rational points**: `g⁻ ∈ G(-s)` lies in `Γ_{V^♭}` exactly when
`g ∈ Γ_V`. -/
@[simp]
theorem negEquiv_mem_rationalPoints_pairFlipSpace_iff (V : FramedHermitianSpace E s)
    (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquiv E s g ∈ (W.pairFlipSpace hc V).rationalPoints ↔
      g ∈ V.rationalPoints :=
  V.negEquiv_mem_rationalPoints_neg_iff _ g

variable [DecidableEq (InfinitePlace E)] (V : FramedHermitianSpace E s)
  (T : FramedHermitianSpace E s')

/-- **The flip in frame coordinates**: for any adelic matrix `Y : T → V^♭`, the flip carries the
frame coordinates of `Y` in `Hom(T, V^♭)` to the frame coordinates of its form adjoint
`J_T⁻¹ Y* J_V : V → T` in `Hom(V, T)`. -/
theorem pairFlip_equiv_frameCoords
    (Y : Matrix n n' (InfiniteAdeleRing E) × Matrix n n' 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').equiv (adelicUncurry E n n'
        ((((W.pairFlipSpace hc V).frame.1⁻¹ : GL n _) : Matrix n n _) * Y.1 *
            (T.frame.1 : Matrix n' n' _),
          (((W.pairFlipSpace hc V).frame.2⁻¹ : GL n _) : Matrix n n _) * Y.2 *
            (T.frame.2 : Matrix n' n' _))) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) *
            formAdjoint (T.gram.map (algebraMap E _)) (V.gram.map (algebraMap E _)) Y.1 *
            (V.frame.1 : Matrix n n _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) *
            formAdjoint (T.gram.map (algebraMap E _)) (V.gram.map (algebraMap E _)) Y.2 *
            (V.frame.2 : Matrix n n _)) := by
  rw [pairFlip_equiv_adelicUncurry]
  congr 1
  refine Prod.ext ?_ ?_
  · -- `ε_{s′} x_T* = x_T⁻¹ J_T⁻¹` and `(x_V⁻¹)* ε_s = J_V x_V`.
    have hT_inv : (T.gram.map (algebraMap E (InfiniteAdeleRing E)))⁻¹ =
        T.gram⁻¹.map (algebraMap E _) :=
      Matrix.inv_eq_right_inv (GeneralLinearGroup.coe_map_mul_map_inv _ T.isUnit_gram.unit)
    have hT : diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) *
        (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E))ᴴ =
          ((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _) := by
      rw [← T.inv_frame_fst_mul_inv_gram_map_mul_inv_star, ← star_eq_conjTranspose, coe_units_inv,
        nonsing_inv_mul_cancel_right _ _
          ((isUnit_iff_isUnit_det _).1 T.frame.1.isUnit.star)]
    have hV := V.star_inv_frame_fst_mul_diagonal
    rw [star_eq_conjTranspose] at hV
    simp only [formAdjoint_def, hT_inv, conjTranspose_mul, frame_fst_pairFlipSpace]
    simp only [← Matrix.mul_assoc, hT]
    simp only [Matrix.mul_assoc, hV]
  · -- `x_T* = x_T⁻¹ J_T⁻¹` and `(y⁻¹)* = -J_V y` for the finite frame `y = conj κ · x_V` of `V^♭`,
    -- and `κ · conj κ = -1`.
    have hT_inv : (T.gram.map (algebraMap E 𝔸ᶠ[E]))⁻¹ = T.gram⁻¹.map (algebraMap E _) :=
      Matrix.inv_eq_right_inv (GeneralLinearGroup.coe_map_mul_map_inv _ T.isUnit_gram.unit)
    have hT : (T.frame.2 : Matrix n' n' 𝔸ᶠ[E])ᴴ =
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _) := by
      rw [← Matrix.one_mul (_ᴴ), ← T.inv_frame_snd_mul_inv_gram_map_mul_inv_star,
        ← star_eq_conjTranspose, coe_units_inv, nonsing_inv_mul_cancel_right _ _
          ((isUnit_iff_isUnit_det _).1 T.frame.2.isUnit.star)]
    have hV := (W.pairFlipSpace hc V).star_inv_frame_snd
    rw [star_eq_conjTranspose, gram_pairFlipSpace, val_frame_snd_pairFlipSpace,
      Matrix.map_neg _ (map_neg _)] at hV
    simp only [formAdjoint_def, hT_inv, conjTranspose_mul, hT, hV]
    simp only [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, smul_smul,
      mul_comm (W.pairFlipScalar c), W.star_pairFlipScalar_mul_self hc, neg_smul, one_smul,
      neg_neg, Matrix.mul_assoc]

/-- **The flip on form adjoints in frame coordinates**: for any adelic matrix `w : V → T`, the flip
carries the frame coordinates of `w† : T → V^♭` in `Hom(T, V^♭)` to the frame coordinates of `w`
in `Hom(V, T)`. -/
theorem pairFlip_equiv_formAdjoint_frameCoords
    (w : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').equiv (adelicUncurry E n n'
        ((((W.pairFlipSpace hc V).frame.1⁻¹ : GL n _) : Matrix n n _) *
            formAdjoint (V.gram.map (algebraMap E _)) (T.gram.map (algebraMap E _)) w.1 *
            (T.frame.1 : Matrix n' n' _),
          (((W.pairFlipSpace hc V).frame.2⁻¹ : GL n _) : Matrix n n _) *
            formAdjoint (V.gram.map (algebraMap E _)) (T.gram.map (algebraMap E _)) w.2 *
            (T.frame.2 : Matrix n' n' _))) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * w.1 * (V.frame.1 : Matrix n n _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * w.2 * (V.frame.2 : Matrix n n _)) := by
  have h_adj {R : Type _} [CommRing R] [StarRing R] [Algebra E R]
      (hstar : ∀ x : E, algebraMap E R (star x) = star (algebraMap E R x)) (M : Matrix n' n R) :
      formAdjoint (T.gram.map (algebraMap E R)) (V.gram.map (algebraMap E R))
          (formAdjoint (V.gram.map (algebraMap E R)) (T.gram.map (algebraMap E R)) M) = M :=
    formAdjoint_formAdjoint
      (by rw [IsHermitian, RingHom.mapMatrix_apply, ← conjTranspose_map _ hstar,
        V.isHermitian_gram.eq])
      (by rw [IsHermitian, RingHom.mapMatrix_apply, ← conjTranspose_map _ hstar,
        T.isHermitian_gram.eq])
      ((isUnit_iff_isUnit_det _).1 (V.isUnit_gram.map (RingHom.mapMatrix (algebraMap E R))))
      ((isUnit_iff_isUnit_det _).1 (T.isUnit_gram.map (RingHom.mapMatrix (algebraMap E R)))) M
  rw [W.pairFlip_equiv_frameCoords hc V T
    (formAdjoint (V.gram.map (algebraMap E _)) (T.gram.map (algebraMap E _)) w.1,
      formAdjoint (V.gram.map (algebraMap E _)) (T.gram.map (algebraMap E _)) w.2)]
  dsimp only
  rw [h_adj fun x ↦ algebraMap_star_comm x, h_adj fun x ↦ algebraMap_star_comm x]

/-- **The flip on rational maps**: the flip carries the rational vector of `γ ∈ Hom(T, V^♭)` to
that of the form adjoint `J_T⁻¹ γ* J_V ∈ Hom(V, T)`. -/
theorem pairFlip_equiv_rationalVectors_vec (γ : Matrix n n' E) :
    (W.pairFlip hc s s').equiv ((T.hom (W.pairFlipSpace hc V)).rationalVectors (vec γᵀ)) =
      (V.hom T).rationalVectors (vec (formAdjoint T.gram V.gram γ)ᵀ) := by
  have h_map {R : Type _} [CommRing R] [StarRing R] [Algebra E R]
      (hstar : ∀ x : E, algebraMap E R (star x) = star (algebraMap E R x)) :
      formAdjoint (T.gram.map (algebraMap E R)) (V.gram.map (algebraMap E R))
          (γ.map (algebraMap E R)) = (formAdjoint T.gram V.gram γ).map (algebraMap E R) := by
    have hT_inv : (T.gram.map (algebraMap E R))⁻¹ = T.gram⁻¹.map (algebraMap E R) :=
      Matrix.inv_eq_right_inv (GeneralLinearGroup.coe_map_mul_map_inv _ T.isUnit_gram.unit)
    rw [formAdjoint_def, formAdjoint_def, Matrix.map_mul, Matrix.map_mul, hT_inv,
      ← conjTranspose_map _ hstar]
  rw [FramedHermitianSpace.rationalVectors_hom, FramedHermitianSpace.rationalVectors_hom]
  simp only [← coe_units_inv]
  rw [W.pairFlip_equiv_frameCoords hc V T (γ.map (algebraMap E _), γ.map (algebraMap E _))]
  dsimp only
  rw [h_map fun x ↦ algebraMap_star_comm x, h_map fun x ↦ algebraMap_star_comm x]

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

/-- **Theta functionals under the flip, for any measures**: for theta functionals `θ` of
`Hom(V, T)` and `θ^♭` of `Hom(T, V^♭)`, for any measures on the quotients, there is `d ≠ 0` with
`θ^♭(D f) = d θ(f)` for every datum `f` on `Hom(V, T)`. For right-invariant probability measures `d`
has modulus one (`TauCeti.WeilData.exists_norm_eq_one_apply_pairFlip_map`). -/
theorem exists_ne_zero_apply_pairFlip_map
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)}
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {ν' : Measure (((n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) ⧸
      (T.hom (W.pairFlipSpace hc V)).rationalVectors.range)}
    {θ' : W.spaceOfData (pairSigns (-s) s') →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (T.hom (W.pairFlipSpace hc V)).rationalVectors ν' θ') :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ f, θ' ((W.pairFlip hc s s').map f) = d * θ f := by
  -- Compare both with theta functionals for probability measures.
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.hom T)
  obtain ⟨ν₀', θ₀', _, _, hθ₀'⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (T.hom (W.pairFlipSpace hc V))
  obtain ⟨z, hz, h⟩ := W.exists_norm_eq_one_apply_pairFlip_map hc V T hθ₀ hθ₀'
  obtain ⟨k, hk₀, rfl⟩ := hθ₀.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors _)
    hθ.isLatticeInvariant hθ.ne_zero
  obtain ⟨k', hk₀', rfl⟩ := hθ₀'.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors _)
    hθ'.isLatticeInvariant hθ'.ne_zero
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  refine ⟨k' * z * k⁻¹, mul_ne_zero (mul_ne_zero hk₀' hz₀) (inv_ne_zero hk₀), fun f ↦ ?_⟩
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, h]
  field_simp

end WeilData

end TauCeti
