/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Flip
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Flip
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment

/-!
# Flipping a dual pair

Let `E` be a CM field with Weil data `(j, α, υ)`, `s` and `s′` signs on `n` and `n′`, and `c` a
unit of the integral finite adeles `Ô` with `conj c · c = -1`. Data of the signs `s′ s` on
`n′ × n` are data on `Hom(V, T)` for hermitian spaces `V`, `T` of signs `s`, `s′`; data of the
signs `(-s) s′` on `n × n′` are data on `Hom(T, V⁻)`.

The adjoint `x ↦ (1, c α / conj α) · ε_{s′} x* ε_s` is a change of coordinates from the signs
`(-s) s′` to the signs `s′ s` (`TauCeti.WeilData.pairFlip`): on the real coordinates it is the
adjoint of the Fock model (`TauCeti.Fock.pairFlipCoords`), and on the finite coordinates it is
`z ↦ c · z*`. The finite datum is kept since `(c y*)* (c x*) = -x* y` and the self-dual character
satisfies `ψ₀(conj z) = ψ₀(-z)` (`TauCeti.WeilData.selfDualAddChar_star`), and the finite vacuum
is kept by `TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg`.

The transport `D` along the flip intertwines the pair representations with exchanged groups and
characters `b⁻¹ υ₁^{|n′|}`, `a⁻¹ υ₁^{|n|}`, where `υ₁` is the restriction of `υ` to the norm-one
ideles: `φ(g⁻ y h⁻¹) = h φ(y) g⁻¹` since `g` and `h` are unitary, and the multipliers satisfy
`Δ(k) = conj υ(det k) · Δ(y ↦ g y h⁻¹)` with `k = (x ↦ h x g⁻¹)`
(`TauCeti.WeilData.weilMultiplier_onHom_eq_mul_weilMultiplier_onHom_negEquiv`).

## Main definitions

* `TauCeti.WeilData.pairFlipScalar`: the scalar `κ = α c conj α⁻¹` of the finite part of the flip.
* `TauCeti.WeilData.pairFlip`: the change of coordinates `x ↦ (1, c α / conj α) · ε_{s′} x* ε_s`.

## Main results

* `TauCeti.WeilData.pairFlip_realEquiv_apply`, `TauCeti.WeilData.pairFlip_finEquiv_apply`: the
  real and finite parts of the flip.
* `TauCeti.WeilData.moment_pairFlip_realMap`,
  `TauCeti.Fock.HasFiniteMoments.pairFlip_realMap`: the real part of the flip keeps every moment of
  a Fock vector, and so finite moments.
* `TauCeti.WeilData.pairFlip_finEquiv_smul`: the finite part is conjugate-linear over the finite
  adeles.
* `TauCeti.WeilData.star_pairFlip_finEquiv_dotProduct`: `(c y*)* (c x*) = -x* y`.
* `TauCeti.WeilData.semichar_pairFlip_finEquiv`: `semi(c z*) = semi(z)⁻¹`.
* `TauCeti.WeilData.star_pairFlipScalar_mul_self`: `conj κ · κ = -1`.
* `TauCeti.WeilData.pairFlip_equiv_adelicUncurry`: on adelic matrices the flip is
  `Y ↦ (ε_{s′} Y_∞* ε_s, (c α / conj α) Y_f*)`.
* `TauCeti.WeilData.pairFlip_equiv_onHom_smul`: `φ(g⁻ y h⁻¹) = h φ(y) g⁻¹`.
* `TauCeti.WeilData.pairFlip_realMap_polyVector`: the flip on polynomial vectors.
* `TauCeti.WeilData.pairWeilRep_pairFlip`:
  `ω_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(h, g⁻) D(f) = D(ω_{a,b}(g, h) f)`.

## Attribution

Adapted from `New.flipIdele`, `New.flipCoords`, `New.flipCoords_apply`, `New.flipCoords_map_omega`
and `New.flipCoords_map_pairWeil` in `grh/src/Lib/Weil/DualPair/Flip.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the change of coordinates is a single map of adelic vectors;
here it is given by its real and finite parts, and the unit `c` is a parameter.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)

/-- The finite part `α c conj α⁻¹` of the flip `x ↦ (1, α c conj α⁻¹) · ε_{s′} x* ε_s`. -/
def pairFlipScalar (c : (integralAdeles (𝓞 E) E)ˣ) : 𝔸ᶠ[E] :=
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

variable (c) in
/-- The finite part `z ↦ c · z*` of the flip, for a unit `c` of `Ô`. -/
private def flipFinEquiv : (n × n' → 𝔸ᶠ[E]) ≃ₜ+ (n' × n → 𝔸ᶠ[E]) :=
  ((ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ 𝔸ᶠ[E]) (Equiv.prodComm n n')).trans
    ((starL' ℤ).trans (ContinuousLinearEquiv.smulLeft c))).toContinuousAddEquiv

private theorem flipFinEquiv_apply (z : n × n' → 𝔸ᶠ[E]) (p : n' × n) :
    flipFinEquiv c z p = ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (z p.swap) :=
  (rfl)

/-- `c · z*` is in `Ô^{n′ × n}` exactly when `z ∈ Ô^{n × n′}`. -/
private theorem flipFinEquiv_mem_piIntegralAdeles_iff (z : n × n' → 𝔸ᶠ[E]) :
    flipFinEquiv c z ∈ piIntegralAdeles (𝓞 E) E (n' × n) ↔
      z ∈ piIntegralAdeles (𝓞 E) E (n × n') := by
  have h : flipFinEquiv c z = c • fun p ↦ star (z p.swap) := funext fun p ↦ by
    rw [flipFinEquiv_apply, Pi.smul_apply, Units.smul_def, Subalgebra.smul_def, smul_eq_mul]
  rw [h, Units.smul_mem_piIntegralAdeles_iff, mem_piIntegralAdeles, mem_piIntegralAdeles]
  simp only [star_mem_integralAdeles_iff]
  exact ⟨fun h q ↦ by simpa only [Prod.swap_swap] using h q.swap, fun h p ↦ h p.swap⟩

variable [Fintype n] [Fintype n']

include hc in
/-- `(c y*)* (c x*) = -x* y`, as `conj c · c = -1`. -/
private theorem star_flipFinEquiv_dotProduct (x y : n × n' → 𝔸ᶠ[E]) :
    star (flipFinEquiv c y) ⬝ᵥ flipFinEquiv c x = -(star x ⬝ᵥ y) := by
  have h := coe_star_mul_self_eq_neg_one hc
  simp only [dotProduct, Pi.star_apply, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm n' n) _ _ fun p ↦ ?_
  rw [flipFinEquiv_apply, flipFinEquiv_apply, Equiv.prodComm_apply, star_mul', star_star]
  linear_combination (y p.swap * star (x p.swap)) * h

variable [DecidableEq n] [DecidableEq n'] [DecidableEq (InfinitePlace E)]

variable (s : n → ℤˣ) (s' : n' → ℤˣ)

/-- **The flip** `x ↦ (1, c α / conj α) · ε_{s′} x* ε_s`, for a unit `c` of `Ô` with
`conj c · c = -1`: the change of coordinates, with trivial twist, from the signs `(-s) s′` on
`n × n′` to the signs `s′ s` on `n′ × n`. -/
def pairFlip : W.CoordChange (pairSigns (-s) s') (pairSigns s' s) (RingHom.id ℂ) where
  realEquiv := Fock.pairFlipCoords s' s (InfinitePlace E)
  finEquiv := flipFinEquiv c
  map_heisenbergDatum_realEquiv x y := Fock.heisenbergDatum_pairFlipCoords s' s x y
  gaussian_realEquiv x := Fock.gaussian_pairFlipCoords s' s x
  map_finiteDatum_finEquiv x y := by
    -- `ψ₀(conj z) = ψ₀(-z)` cancels the sign of `(c y*)* (c x*) = -x* y`.
    rw [RingHom.id_apply, finiteDatum_apply, finiteDatum_apply, star_flipFinEquiv_dotProduct hc,
      mul_neg, ← selfDualAddChar_star, star_mul', ← algebraMap_complexConj, map_inv₀, map_ofNat,
      Matrix.star_dotProduct, star_star]
  finiteVacuum_finEquiv :=
    W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _
      (fun x ↦ star_flipFinEquiv_dotProduct hc x x) flipFinEquiv_mem_piIntegralAdeles_iff

/-- The real part of the flip is the adjoint of the Fock model. -/
@[simp]
theorem pairFlip_realEquiv_apply (y : InfinitePlace E × n × n' → ℂ) :
    (W.pairFlip hc s s').realEquiv y = Fock.pairFlipCoords s' s (InfinitePlace E) y :=
  (rfl)

/-- The real part of the flip keeps every moment, since the adjoint of the real coordinates keeps
the sup norm and the measure. -/
@[simp]
theorem moment_pairFlip_realMap (N : ℕ)
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    Fock.moment N ((W.pairFlip hc s s').realMap y) = Fock.moment N y := by
  have h_mp := ReproducingModel.measurePreserving_of_vacuum
    (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (β' := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) (pairSigns (-s) s')))
    (Fock.measure (InfinitePlace E × n' × n)) (Fock.measure (InfinitePlace E × n × n'))
    (W.pairFlip hc s s').gaussian_realEquiv
  have h_norm (x : InfinitePlace E × n × n' → ℂ) : ‖x‖ = ‖(W.pairFlip hc s s').realEquiv x‖ := by
    rw [pairFlip_realEquiv_apply, Fock.norm_pairFlipCoords]
  simp only [Fock.moment_eq_lintegral_ofReal, CoordChange.realMap_apply, RingHom.id_apply, h_norm]
  exact h_mp.lintegral_comp_emb (W.pairFlip hc s s').realEquiv.toHomeomorph.measurableEmbedding
    fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ N * ‖y x‖)

/-- The real part of the flip keeps finite moments. -/
theorem _root_.TauCeti.Fock.HasFiniteMoments.pairFlip_realMap
    {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hy : Fock.HasFiniteMoments y) :
    Fock.HasFiniteMoments ((W.pairFlip hc s s').realMap y) :=
  Fock.hasFiniteMoments_iff.2 fun N ↦ by
    rw [moment_pairFlip_realMap]
    exact hy.moment_ne_top N

/-- The finite part of the flip is `z ↦ c · z*`. -/
@[simp]
theorem pairFlip_finEquiv_apply (z : n × n' → 𝔸ᶠ[E]) (p : n' × n) :
    (W.pairFlip hc s s').finEquiv z p = ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (z p.swap) :=
  flipFinEquiv_apply z p

/-- The finite part of the flip is conjugate-linear over the finite adeles. -/
theorem pairFlip_finEquiv_smul (a : 𝔸ᶠ[E]) (z : n × n' → 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').finEquiv (a • z) = star a • (W.pairFlip hc s s').finEquiv z := by
  funext p
  rw [Pi.smul_apply, pairFlip_finEquiv_apply, pairFlip_finEquiv_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, star_mul', mul_left_comm]

/-- The finite part of the flip negates the hermitian dot product:
`(c y*)* (c x*) = -x* y`. -/
theorem star_pairFlip_finEquiv_dotProduct (x y : n × n' → 𝔸ᶠ[E]) :
    star ((W.pairFlip hc s s').finEquiv y) ⬝ᵥ (W.pairFlip hc s s').finEquiv x = -(star x ⬝ᵥ y) :=
  star_flipFinEquiv_dotProduct hc x y

/-- The finite part of the flip inverts the semicharacter: `semi(c z*) = semi(z)⁻¹`. -/
@[simp]
theorem semichar_pairFlip_finEquiv (z : n × n' → 𝔸ᶠ[E]) :
    W.semichar ((W.pairFlip hc s s').finEquiv z) = (W.semichar z)⁻¹ := by
  rw [semichar_apply, semichar_apply, ← dotProduct, ← dotProduct, ← Pi.star_def, ← Pi.star_def,
    star_pairFlip_finEquiv_dotProduct, mul_neg, AddChar.map_neg_eq_inv]

/-- On the adelic vector of an adelic `n × n′` matrix `Y`, the flip is
`Y ↦ (ε_{s′} Y_∞* ε_s, κ Y_f*)`, with `κ = α c conj α⁻¹`. -/
theorem pairFlip_equiv_adelicUncurry
    (Y : Matrix n n' (InfiniteAdeleRing E) × Matrix n n' 𝔸ᶠ[E]) :
    (W.pairFlip hc s s').equiv (adelicUncurry E n n' Y) = adelicUncurry E n' n
      (diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * Y.1ᴴ *
          diagonal (fun j ↦ ((s j : ℤ) : InfiniteAdeleRing E)),
        W.pairFlipScalar c • Y.2ᴴ) := by
  rw [← W.coordEquiv.apply_symm_apply (adelicUncurry E n n' Y), CoordChange.equiv_coordEquiv,
    coordEquiv_symm_apply, coordEquiv_apply]
  refine Prod.ext ?_ ?_
  · rw [← ContinuousAddEquiv.eq_symm_apply]
    funext ⟨w, i, j⟩
    -- Read through `Φ_w`, the integer entries of `ε_{s′}` and `ε_s` are the signs.
    have h_int (k : ℤ) : Φ.completionEmbedding w ((k : InfiniteAdeleRing E) w) = k := by
      rw [← CMType.infiniteAdeleToComplex_apply, map_intCast]
    simp only [adelicUncurry_apply, pairFlip_realEquiv_apply, Fock.pairFlipCoords_apply,
      pairSigns_apply, Units.val_mul, Int.cast_mul, Prod.swap_prod_mk, realCoord_symm_apply, vec,
      transpose_apply, map_mul, map_inv₀, Complex.conj_ofReal, transpose_mul, diagonal_transpose,
      transpose_smul, vec_smul, diagonal_mul, mul_diagonal, conjTranspose_apply,
      InfiniteAdeleRing.mul_apply, h_int,
      CMType.completionEmbedding_star_apply]
    ring
  · funext q
    simp only [adelicUncurry_apply, finCoord_symm_apply, Units.smul_def, finCoord_apply,
      Pi.smul_apply, pairFlip_finEquiv_apply, vec, Prod.snd_swap, Prod.fst_swap, transpose_apply,
      smul_eq_mul, star_mul', transpose_mul, diagonal_transpose, transpose_smul, vec_smul,
      conjTranspose_apply, pairFlipScalar_def]
    ring

/-- The flip carries `y ↦ g y h⁻¹` to `x ↦ h x g⁻¹`: `φ(g⁻ y h⁻¹) = h φ(y) g⁻¹` for `g ∈ G(s)`,
`h ∈ G(s′)`, where `g⁻ ∈ G(-s)` has the matrices of `g`. -/
theorem pairFlip_equiv_onHom_smul (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (x : (n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E])) :
    (W.pairFlip hc s s').equiv
        (adelicUnitaryGroup.onHom E s' (-s) (h, adelicUnitaryGroup.negEquiv E s g) • x) =
      adelicUnitaryGroup.onHom E s s' (g, h) • (W.pairFlip hc s s').equiv x := by
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n n').surjective x
  rw [adelicUnitaryGroup.onHom_smul_adelicUncurry, pairFlip_equiv_adelicUncurry,
    pairFlip_equiv_adelicUncurry, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    adelicUnitaryGroup.coe_negEquiv]
  congr 1
  refine Prod.ext ?_ ?_
  · -- At the infinite places, `ε_{s′} (h⁻¹)* = h ε_{s′}` and `g* ε_s = ε_s g⁻¹`.
    dsimp only
    have hh' := mul_conjTranspose_val_inv_eq_val_mul_of_mem_unitaryGroupOf
      (diagonal_intCast_units_mul_self s') h.property.1
    have hg := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property.1
    have hg' : (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : GL n _) : Matrix n n _)ᴴ *
        diagonal (fun j ↦ ((s j : ℤ) : InfiniteAdeleRing E)) =
          diagonal (fun j ↦ ((s j : ℤ) : InfiniteAdeleRing E)) *
            (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _) := by
      rw [← star_eq_conjTranspose]
      exact hg.symm
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [hh']
    simp only [Matrix.mul_assoc]
    rw [hg']
  · -- At the finite places, `(h⁻¹)* = h` and `g* = g⁻¹`.
    dsimp only
    rw [conjTranspose_mul, conjTranspose_mul,
      (star_eq_conjTranspose _).symm.trans
        (coe_inv_eq_star_of_mem_unitarySubgroup (inv_mem h.property.2)).symm, inv_inv,
      (star_eq_conjTranspose _).symm.trans
        (coe_inv_eq_star_of_mem_unitarySubgroup g.property.2).symm]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The real part of the flip carries the polynomial vector of `P` to that of its signed transpose
`X_{τ,i,j} ↦ s′_i s_j X_{τ,j,i}` (`TauCeti.Fock.pairFlipPoly`). -/
theorem pairFlip_realMap_polyVector (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    (W.pairFlip hc s s').realMap (Fock.polyVector _ P) =
      Fock.polyVector _ (Fock.pairFlipPoly s' s (InfinitePlace E) ℂ P) := by
  rw [← Fock.pairFlip_polyVector]
  refine ReproducingModel.ext fun y ↦ ?_
  rw [CoordChange.realMap_apply, pairFlip_realEquiv_apply, Fock.pairFlip_apply, RingHom.id_apply]

end WeilData

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ)

variable [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The pair representation under the flip**: for `E` containing primitive fourth and seventh
roots of unity, `c` a unit of `Ô` with `conj c · c = -1`, `g ∈ G(s)`, `h ∈ G(s′)`, `g⁻ ∈ G(-s)`
with the matrices of `g`, and `υ₁` the restriction of `υ` to the norm-one ideles, the transport
`D` along the flip satisfies
`ω_{b⁻¹ υ₁^{|n′|}, a⁻¹ υ₁^{|n|}}(h, g⁻) D(f) = D(ω_{a,b}(g, h) f)`. -/
theorem pairWeilRep_pairFlip (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s' (-s) (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
        (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) h₄ h₇
        (h, adelicUnitaryGroup.negEquiv E s g) ((W.pairFlip hc s s').map f) =
      (W.pairFlip hc s s').map (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  -- The flip intertwines `x ↦ h x g⁻¹` and `y ↦ g y h⁻¹`, whose multipliers differ by `υ`.
  have hω := CoordChange.map_dataWeilRep W h₄ h₇ (W.pairFlip hc s s')
    (pairFlip_equiv_onHom_smul W hc s s' g h)
    (W.weilMultiplier_onHom_eq_mul_weilMultiplier_onHom_negEquiv s s' g h) f
  -- `det(x ↦ h x g⁻¹) = (det h)^{|n|} (det g)^{-|n′|}`.
  have h_char : (pairCharacter s' (-s) (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
      (a⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
        (h, adelicUnitaryGroup.negEquiv E s g) : ℂ) =
      (pairCharacter s s' a b (g, h) : ℂ) * (W.υ (adelicUnitaryGroup.det E (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ : IdeleGroup (𝓞 E) E) : ℂ) := by
    -- `det(y ↦ g y h⁻¹) = (det k)⁻¹`, and the characters of `(h, g⁻)` invert those of `(g, h)`.
    have h_det : adelicUnitaryGroup.det E (pairSigns (-s) s')
        (adelicUnitaryGroup.onHom E s' (-s) (h, adelicUnitaryGroup.negEquiv E s g)) =
          adelicUnitaryGroup.det E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ := by
      rw [map_inv, adelicUnitaryGroup.det_onHom, adelicUnitaryGroup.det_onHom,
        adelicUnitaryGroup.det_negEquiv, mul_inv, ← inv_pow, ← inv_pow, inv_inv]
      exact mul_comm _ _
    have h_pc : (pairCharacter s' (-s) b a (h, adelicUnitaryGroup.negEquiv E s g) : ℂ)⁻¹ =
        pairCharacter s s' a b (g, h) := by
      simp only [pairCharacter_apply, adelicUnitaryGroup.det_negEquiv, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_inv, inv_inv]
      exact mul_comm _ _
    rw [coe_pairCharacter_inv_mul_pow, h_pc, h_det]
  rw [pairWeilRep_apply, pairWeilRep_apply, map_smulₛₗ, hω, smul_smul, RingHom.id_apply, h_char]

end WeilData

end TauCeti
