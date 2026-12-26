/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import TauCeti.RingTheory.IntegralOrder.Star.Order
public import TauCeti.RingTheory.Semisimple.PositiveInvolution
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Integral PEL data

An *integral PEL datum* `(O, *, L, ⟨·,·⟩, h)` consists of a star-order `O` in a `ℚ`-algebra `B`
whose involution `*` is positive, a symplectic `O`-lattice `(L, ⟨·,·⟩)`, and an `ℝ`-algebra
homomorphism `h : ℂ → End_{O ⊗ ℝ}(L ⊗ ℝ)` such that

1. `⟨h(z) x, y⟩ = ⟨x, h(conj z) y⟩` for all `z ∈ ℂ` and `x, y ∈ L ⊗ ℝ`, and
2. the form `(x, y) ↦ ⟨x, h(√−1) y⟩` on `L ⊗ ℝ` is symmetric and positive definite.

Here `⟨·,·⟩` is the scalar-valued pairing `ψ`, so that `ψ(x, h(√−1) x) > 0` for `x ≠ 0`; in terms
of the `ℤ(1)`-valued pairing `φ = 2π√−1 ψ` this is the positivity of `(1/√−1) φ(x, h(√−1) y)`.
These data index the PEL moduli problems of abelian schemes with polarization, endomorphisms and
level structure. Neither faithfulness of the action of `O` nor `L ≠ 0` is required.

The lattice is a `TauCeti.SymplecticOLattice O V` in a rational vector space `V`, and `L ⊗ ℝ` is
`ℝ ⊗[ℤ] L.lattice`, on which `L.baseChange ℝ` is the real pairing and
`baseChangeToModuleEnd ℤ ℝ O L.lattice` the real action of `O`. The underlying algebra is
automatically finite-dimensional, since it contains an order
(`TauCeti.IntegralOrder.IsOrder.finite_ambient`), and semisimple, since its involution is
positive (`TauCeti.IntegralPELDatum.isSemisimpleRing`).

Equivalently, `h` is determined by the `O`-linear almost complex structure `J = h(√−1)`, through
`h(a + b√−1) = a + bJ`. Condition (1) says that `J` preserves the real pairing, and (2) that the
pairing tames `J`: these are exactly the compatibility of `J` with the real symplectic form
(`TauCeti.IntegralPELDatum.compatible`), and conversely every compatible `O`-linear `J` comes from
a unique datum (`TauCeti.IntegralPELDatum.ofCompatible`). Symmetry in (2) follows from (1) and
alternation (`TauCeti.IntegralPELDatum.baseChange_J_symm`), and nondegeneracy of the real pairing
from (2) (`TauCeti.IntegralPELDatum.nondegenerate_real`).

## Main definitions

* `TauCeti.IntegralPELDatum L`: the integral PEL data on a symplectic `O`-lattice `L`.
* `TauCeti.IntegralPELDatum.J`: the almost complex structure `h(√−1)`.
* `TauCeti.IntegralPELDatum.symplecticForm`: the real pairing, as a symplectic form.
* `TauCeti.IntegralPELDatum.ofCompatible`: the datum of a compatible `O`-linear almost complex
  structure.
* `TauCeti.IntegralPELDatum.ofRat`: the datum of a rational complex structure on `V` which commutes
  with `O`, preserves the pairing and is tamed by it.
* `TauCeti.IntegralPELDatum.zero`: the datum on the zero lattice.

## Main results

* `TauCeti.IntegralPELDatum.ext`: a datum is determined by `h(√−1)`.
* `TauCeti.IntegralPELDatum.h_apply`: `h(z) = Re z + Im z · J`.
* `TauCeti.IntegralPELDatum.compatible`: the real pairing is compatible with `J`.
* `TauCeti.IntegralPELDatum.ofCompatible_J`: every datum is the datum of its complex structure.
* `TauCeti.IntegralPELDatum.baseChange_neg_J_neg`, `TauCeti.IntegralPELDatum.wrong_sign`: the form
  `⟨x, -J x⟩` is negative definite, so if `V ≠ 0`, composing `h` with complex conjugation, that is
  replacing `J` by `-J`, never gives a datum.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Condition 1.2.1.2 and Definition 1.2.1.3, pp. 46–47.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §4 and §5.
-/

public section

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℚ B] {O : StarOrder B}
  {V : Type*} [AddCommGroup V] [Module ℚ V] [Module O V]

variable (L : SymplecticOLattice O V) in
/-- An **integral PEL datum** on a symplectic `O`-lattice `L`, for a star-order `O` in a
`ℚ`-algebra `B` with involution: the involution of `B` is positive, and
`h : ℂ → End_{O ⊗ ℝ}(L ⊗ ℝ)` is an `ℝ`-algebra homomorphism with
`⟨h(z) x, y⟩ = ⟨x, h(conj z) y⟩` and `⟨x, h(√−1) x⟩ > 0` for `x ≠ 0`, where `⟨·,·⟩` is the real
extension of the pairing of `L`. -/
structure IntegralPELDatum where
  /-- **Positivity of the involution**: `Trd_{B/ℚ}(x x*) > 0` for every nonzero `x ∈ B`. -/
  semisimpleReducedTrace_mul_star_pos (x : B) (hx : x ≠ 0) :
    0 < Algebra.semisimpleReducedTrace ℚ B (x * star x)
  /-- The homomorphism `h : ℂ → End(L ⊗ ℝ)`. -/
  h : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℤ] L.lattice)
  /-- Each `h(z)` commutes with the action of `O ⊗ ℝ`. -/
  commute_h (z : ℂ) (a : O) : Commute (h z) (baseChangeToModuleEnd ℤ ℝ O L.lattice a)
  /-- The adjoint of `h(z)` for the real pairing is `h(conj z)`. -/
  h_adjoint (z : ℂ) (x y : ℝ ⊗[ℤ] L.lattice) :
    L.baseChange ℝ (h z x) y = L.baseChange ℝ x (h (conj z) y)
  /-- **Positivity**: `⟨x, h(√−1) x⟩ > 0` for every nonzero `x ∈ L ⊗ ℝ`. -/
  pos (x : ℝ ⊗[ℤ] L.lattice) (hx : x ≠ 0) : 0 < L.baseChange ℝ x (h Complex.I x)

namespace IntegralPELDatum

variable {L : SymplecticOLattice O V} (D : IntegralPELDatum L)

/-- A datum is determined by `h(√−1)`, since `ℂ` is generated by `√−1` as an `ℝ`-algebra. -/
@[ext]
theorem ext {D D' : IntegralPELDatum L} (hI : D.h Complex.I = D'.h Complex.I) : D = D' := by
  obtain ⟨_, h, _, _, _⟩ := D
  obtain ⟨_, h', _, _, _⟩ := D'
  obtain rfl : h = h' := Complex.algHom_ext hI
  rfl

/-- The positive involution of `B`, whose involution is the given one. -/
def positiveInvolution : PositiveInvolution B :=
  .ofStarRing D.semisimpleReducedTrace_mul_star_pos

/-- The involution of `IntegralPELDatum.positiveInvolution` is the involution of `B`. -/
@[simp]
theorem toStarRing_positiveInvolution : D.positiveInvolution.toStarRing = ‹StarRing B› :=
  (rfl)

/-- **The algebra of an integral PEL datum is semisimple**: it is finite-dimensional, as it
contains an order, and its involution is positive. -/
theorem isSemisimpleRing (D : IntegralPELDatum L) : IsSemisimpleRing B :=
  have := O.isOrder.finite_ambient
  D.positiveInvolution.isSemisimpleRing

/-! ### The complex structure -/

/-- The almost complex structure `J = h(√−1)` of an integral PEL datum. -/
def J : AlmostComplexStructure (ℝ ⊗[ℤ] L.lattice) where
  toLinearMap := D.h Complex.I
  square_neg := by
    rw [← Module.End.mul_eq_comp, ← map_mul, Complex.I_mul_I, map_neg, map_one,
      Module.End.one_eq_id]

@[simp]
theorem toLinearMap_J : D.J.toLinearMap = D.h Complex.I :=
  (rfl)

theorem J_apply (x : ℝ ⊗[ℤ] L.lattice) : D.J x = D.h Complex.I x :=
  (rfl)

/-- `h(a + b√−1) = a + bJ`. -/
theorem h_apply (z : ℂ) : D.h z = algebraMap ℝ _ z.re + z.im • D.J.toLinearMap := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, map_mul, ← Complex.coe_algebraMap, AlgHom.commutes, AlgHom.commutes,
    ← Algebra.smul_def, toLinearMap_J]

/-- `J` commutes with the action of `O ⊗ ℝ`. -/
theorem commute_J (a : O) :
    Commute D.J.toLinearMap (baseChangeToModuleEnd ℤ ℝ O L.lattice a) :=
  D.commute_h Complex.I a

/-- `J` is skew-adjoint for the real pairing: `⟨J x, y⟩ = -⟨x, J y⟩`. -/
theorem baseChange_J_left_eq_neg (x y : ℝ ⊗[ℤ] L.lattice) :
    L.baseChange ℝ (D.J x) y = -L.baseChange ℝ x (D.J y) := by
  rw [J_apply, D.h_adjoint, Complex.conj_I, map_neg, LinearMap.neg_apply, map_neg, J_apply]

/-- `J` preserves the real pairing: `⟨J x, J y⟩ = ⟨x, y⟩`. -/
theorem baseChange_J_J (x y : ℝ ⊗[ℤ] L.lattice) :
    L.baseChange ℝ (D.J x) (D.J y) = L.baseChange ℝ x y := by
  rw [baseChange_J_left_eq_neg, D.J.apply_apply, map_neg, neg_neg]

/-- **Symmetry** of the form `(x, y) ↦ ⟨x, J y⟩`. -/
theorem baseChange_J_symm (x y : ℝ ⊗[ℤ] L.lattice) :
    L.baseChange ℝ x (D.J y) = L.baseChange ℝ y (D.J x) := by
  rw [← LinearMap.IsAlt.neg (L.baseChange_isAlt ℝ) (D.J x) y, baseChange_J_left_eq_neg, neg_neg]

/-- **Positivity** of the form `(x, y) ↦ ⟨x, J y⟩`, in the convention of
`TauCeti.SymplecticForm.Tames`. -/
theorem baseChange_J_pos {x : ℝ ⊗[ℤ] L.lattice} (hx : x ≠ 0) :
    0 < L.baseChange ℝ x (D.J x) :=
  D.pos x hx

/-- The real pairing of an integral PEL datum, as a symplectic form: it is nondegenerate since it
tames `J`. -/
def symplecticForm : SymplecticForm (ℝ ⊗[ℤ] L.lattice) :=
  SymplecticForm.ofTames (J := D.J) (L.baseChange ℝ) (L.baseChange_isAlt ℝ)
    fun _ hx ↦ D.baseChange_J_pos hx

@[simp]
theorem symplecticForm_toBilinForm : D.symplecticForm.toBilinForm = L.baseChange ℝ :=
  SymplecticForm.ofTames_toBilinForm _ _

/-- **The real pairing is nondegenerate** as soon as the lattice carries an integral PEL datum,
even though the integral pairing need not be perfect. -/
theorem nondegenerate_real (D : IntegralPELDatum L) : (L.baseChange ℝ).Nondegenerate :=
  D.symplecticForm_toBilinForm ▸ D.symplecticForm.nondegenerate

/-- **The real pairing is compatible with `J`**: it is `J`-invariant and `⟨x, J x⟩ > 0` for
`x ≠ 0`. -/
theorem compatible : D.symplecticForm.Compatible D.J :=
  .of_tames ((SymplecticForm.invariant_iff _ _).mpr fun x y ↦ by
    simpa only [symplecticForm_toBilinForm] using D.baseChange_J_J x y)
    (SymplecticForm.tames_ofTames _ _)

/-- **Negative definiteness for the wrong sign**: replacing `J = h(√−1)` by `-J`, the form
`(x, y) ↦ ⟨x, -J y⟩` is negative definite. -/
theorem baseChange_neg_J_neg {x : ℝ ⊗[ℤ] L.lattice} (hx : x ≠ 0) :
    L.baseChange ℝ x (-D.J x) < 0 := by
  rw [map_neg, neg_neg_iff_pos]
  exact D.baseChange_J_pos hx

/-- **The wrong sign.** If `V ≠ 0`, composing `h` with complex conjugation, which replaces
`J = h(√−1)` by `-J`, never gives an integral PEL datum, since the form `⟨x, -J x⟩` is negative
definite (`TauCeti.IntegralPELDatum.baseChange_neg_J_neg`). On the zero lattice `J = -J = 0`, and
the hypothesis is needed. -/
theorem wrong_sign [Nontrivial V] (D' : IntegralPELDatum L) :
    D'.h ≠ D.h.comp (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) := by
  intro hD
  obtain ⟨v, hv⟩ := exists_ne (0 : ℝ ⊗[ℚ] V)
  set x := (L.baseChangeEquiv ℝ).symm v
  have hx : x ≠ 0 := by simpa [x] using hv
  have h' := D'.pos x hx
  rw [hD, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe, Complex.conj_I, map_neg,
    LinearMap.neg_apply, ← J_apply] at h'
  exact h'.not_gt (D.baseChange_neg_J_neg hx)

/-! ### Data from compatible complex structures -/

section OfCompatible

variable (hB : ∀ x : B, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (x * star x))
  (J : AlmostComplexStructure (ℝ ⊗[ℤ] L.lattice))
  (hJ : ∀ a : O, Commute J.toLinearMap (baseChangeToModuleEnd ℤ ℝ O L.lattice a))
  (ω : SymplecticForm (ℝ ⊗[ℤ] L.lattice)) (hω : ω.toBilinForm = L.baseChange ℝ)
  (hc : ω.Compatible J)

/-- **The integral PEL datum of a compatible complex structure.** For a positive involution of
`B`, an almost complex structure `J` on `L ⊗ ℝ` commuting with `O` and compatible with the real
pairing defines the integral PEL datum with `h(a + b√−1) = a + bJ`. -/
def ofCompatible : IntegralPELDatum L where
  semisimpleReducedTrace_mul_star_pos := hB
  h := Complex.liftAux J.toLinearMap J.toLinearMap_mul_self
  commute_h z a := by
    rw [Complex.liftAux_apply]
    exact (Algebra.commute_algebraMap_left _ _).add_left ((hJ a).smul_left _)
  h_adjoint z x y := by
    have hJ' := J.bilinForm_apply_left_eq_neg_apply_right (g := L.baseChange ℝ)
      fun v w ↦ hω ▸ hc.invariant_apply v w
    simp [Complex.liftAux_apply, hJ']
  pos x hx := by
    rw [Complex.liftAux_apply_I, ← hω]
    exact hc.tames x hx

@[simp]
theorem J_ofCompatible : (ofCompatible hB J hJ ω hω hc).J = J :=
  AlmostComplexStructure.ext fun x ↦ by simp [ofCompatible]

/-- Every integral PEL datum is the datum of its complex structure. -/
theorem ofCompatible_J (D : IntegralPELDatum L) :
    ofCompatible D.semisimpleReducedTrace_mul_star_pos D.J D.commute_J D.symplecticForm
      D.symplecticForm_toBilinForm D.compatible = D :=
  ext <| by simp [ofCompatible]

end OfCompatible

/-! ### Data from rational complex structures -/

section OfRat

variable (hB : ∀ x : B, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (x * star x))
  (J : V →ₗ[ℚ] V) (hJ : ∀ v, J (J v) = -v) (hJO : ∀ (a : O) (v : V), J (a • v) = a • J v)
  (hinv : ∀ v w, L.pairing (J v) (J w) = L.pairing v w)
  (hpos : ∀ v, v ≠ 0 → 0 < L.pairing v (J v))

include hJ in
/-- The real extension of a rational complex structure, on `L ⊗ ℝ`. -/
private def realJ : AlmostComplexStructure (ℝ ⊗[ℤ] L.lattice) :=
  .ofLinearMap ((L.baseChangeEquiv ℝ).symm.conj (J.baseChange ℝ)) fun x ↦ by
    have hJJ : J ∘ₗ J = -LinearMap.id := LinearMap.ext hJ
    suffices h : ∀ y, J.baseChange ℝ (J.baseChange ℝ y) = -y by simp [h]
    intro y
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hJJ, LinearMap.baseChange_neg,
      LinearMap.baseChange_id, LinearMap.neg_apply, LinearMap.id_apply]

private theorem baseChangeEquiv_realJ (x : ℝ ⊗[ℤ] L.lattice) :
    L.baseChangeEquiv ℝ (realJ J hJ x) = J.baseChange ℝ (L.baseChangeEquiv ℝ x) := by
  simp [realJ]

include hpos in
private theorem baseChange_realJ_pos {x : ℝ ⊗[ℤ] L.lattice} (hx : x ≠ 0) :
    0 < L.baseChange ℝ x (realJ J hJ x) := by
  have := Submodule.IsFullLattice.finiteDimensional ℚ L.lattice
  have hQ : (LinearMap.BilinMap.toQuadraticMap (L.pairing.compl₁₂ LinearMap.id J)).PosDef :=
    fun v hv ↦ hpos v hv
  have hR := (LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff (K := ℝ) _).mpr hQ
    (L.baseChangeEquiv ℝ x) (by simpa using hx)
  rw [← L.baseChange_pairing_baseChangeEquiv, baseChangeEquiv_realJ]
  simpa using hR

include hJO in
private theorem commute_realJ (a : O) :
    Commute (realJ J hJ).toLinearMap (baseChangeToModuleEnd ℤ ℝ O L.lattice a) := by
  have h : J ∘ₗ (DistribSMul.toAddMonoidHom V a).toRatLinearMap =
      (DistribSMul.toAddMonoidHom V a).toRatLinearMap ∘ₗ J :=
    LinearMap.ext fun v ↦ hJO a v
  refine LinearMap.ext fun x ↦ (L.baseChangeEquiv ℝ).injective ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, baseChangeEquiv_realJ,
    L.baseChangeEquiv_baseChangeToModuleEnd, L.baseChangeEquiv_baseChangeToModuleEnd,
    baseChangeEquiv_realJ, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h,
    LinearMap.baseChange_comp, LinearMap.comp_apply]

include hinv in
private theorem baseChange_realJ_realJ (x y : ℝ ⊗[ℤ] L.lattice) :
    L.baseChange ℝ (realJ J hJ x) (realJ J hJ y) = L.baseChange ℝ x y := by
  have h := LinearMap.BilinForm.baseChange_compl₁₂ (A := ℝ) L.pairing J J
  rw [show L.pairing.compl₁₂ J J = L.pairing from LinearMap.ext₂ hinv] at h
  rw [← L.baseChange_pairing_baseChangeEquiv, ← L.baseChange_pairing_baseChangeEquiv,
    baseChangeEquiv_realJ, baseChangeEquiv_realJ, LinearMap.congr_fun₂ h (L.baseChangeEquiv ℝ x),
    LinearMap.compl₁₂_apply]

/-- **The integral PEL datum of a rational complex structure.** For a positive involution of `B`,
a `ℚ`-linear `J : V → V` with `J² = -1`, commuting with `O`, preserving the pairing and with
`⟨v, J v⟩ > 0` for `v ≠ 0`, extends to `L ⊗ ℝ = ℝ ⊗[ℚ] V` as the complex structure of an integral
PEL datum. -/
def ofRat : IntegralPELDatum L :=
  ofCompatible hB (realJ J hJ) (commute_realJ J hJ hJO)
    (SymplecticForm.ofTames (J := realJ J hJ) (L.baseChange ℝ) (L.baseChange_isAlt ℝ)
      fun _ hx ↦ baseChange_realJ_pos J hJ hpos hx)
    (SymplecticForm.ofTames_toBilinForm _ _)
    (.of_tames ((SymplecticForm.invariant_iff _ _).mpr fun x y ↦ by
      simpa only [SymplecticForm.ofTames_toBilinForm] using baseChange_realJ_realJ J hJ hinv x y)
      (SymplecticForm.tames_ofTames _ _))

/-- The complex structure of `IntegralPELDatum.ofRat` is the real extension of the rational one,
read through `L ⊗ ℝ = ℝ ⊗[ℚ] V`. -/
theorem baseChangeEquiv_J_ofRat (x : ℝ ⊗[ℤ] L.lattice) :
    L.baseChangeEquiv ℝ ((ofRat hB J hJ hJO hinv hpos).J x) =
      J.baseChange ℝ (L.baseChangeEquiv ℝ x) := by
  have hJ' : (ofRat hB J hJ hJO hinv hpos).J = realJ J hJ := J_ofCompatible ..
  rw [hJ', baseChangeEquiv_realJ]

end OfRat

/-! ### The zero datum -/

variable (V) in
/-- **The zero datum**: for a positive involution of `B`, the zero lattice carries a unique
integral PEL datum, with `h = 0`. -/
def zero [Subsingleton V]
    (hB : ∀ x : B, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (x * star x)) :
    IntegralPELDatum (SymplecticOLattice.zero O V) where
  semisimpleReducedTrace_mul_star_pos := hB
  h := Complex.liftAux 0 (Subsingleton.elim _ _)
  commute_h _ _ := Subsingleton.elim _ _
  h_adjoint _ _ _ := congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  pos _ hx := (hx (Subsingleton.elim _ _)).elim

instance [Subsingleton V] : Subsingleton (IntegralPELDatum (SymplecticOLattice.zero O V)) :=
  ⟨fun _ _ ↦ ext (Subsingleton.elim _ _)⟩

end IntegralPELDatum

end TauCeti
