/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Current.Wakimoto.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Kaehler.MvPolynomial
import TauCeti.RingTheory.Kaehler.TensorDerivationEquiv

/-!
# The one-cochain correcting an action on an affine space

Let `ρ` be an action of a Lie algebra `L` by polynomial vector fields on the affine space with
functions `O = R[x_i]`, for finitely many variables, and let `c : L → O ⊗ 𝔟` be a correction of `ρ`
with values in a Lie algebra `𝔟`, that is `c [x, y] = ρ x (c y) - ρ y (c x) + [c x, c y]`. The
states `ρ x + c x` of the tensor product of the beta-gamma system with a vertex algebra with
currents of `𝔟` are not affine currents of `L`, because of the double contractions of the fields
`ρ x` and of the two-point functions of the currents. This file constructs the one-forms `φ x` which
correct them, when `L` contains a Lie subalgebra `𝔫` acting simply transitively by strictly
triangular vector fields and `c` vanishes on `𝔫`
(`TauCeti.CurrentAlgebra.IsTriangularFrame`). The example is the big cell of a flag variety, with
`𝔫` the nilpotent radical of a Borel subalgebra.

**The cochain.** Let `Φ` be an invariant symmetric form on `L` with `Φ(𝔫, 𝔫) = 0`. The operator
product expansion of the fields of `𝔫`, which need no correction, with the other fields forces
`ι_{ρ n} (φ y) = tr (J_{ρ n} J_{ρ y}) - Φ(n, y)` for `n ∈ 𝔫`, where `J` is the Jacobian matrix. As
`𝔫` acts simply transitively, these contractions define a unique one-form `φ y`
(`TauCeti.CurrentAlgebra.IsTriangularFrame.oneForm`).

**The shifted level.** Suppose that the additive groups of `R` and of the space of states are
torsion-free, and that the form of the currents of `𝔟` is invariant and symmetric. With this
one-form the operator product expansion then holds for all pairs of elements of `L` as soon as its
double pole is correct at the origin of the affine space: the errors of the double poles generate an
ideal of `O` stable under all derivations, and over a ring with torsion-free additive group such an
ideal is zero if its elements vanish at the origin. Let `𝔭` be
the stabilizer of the origin, a Lie subalgebra complementary to `𝔫`. The double contraction of the
fields of `y, z ∈ 𝔭` at the origin is the trace form `tr_{L/𝔭} (ad y ad z)`
(`TauCeti.CurrentAlgebra.IsTriangularFrame.constantCoeff_doubleContraction`), so the condition is
that the levels of the two currents differ by this trace form. For a Borel subalgebra `𝔭` with
Cartan subalgebra `𝔥`, the trace form is half the Killing form on `𝔥`, which is the shift by the
critical level.

By the universal property of the affine vertex algebra of `L`
(`TauCeti.CurrentAlgebra.vacuumVertexLift`) these affine currents define a homomorphism from it, the
**Wakimoto homomorphism**; for `gl_n` see `TauCeti.Algebra.Lie.Current.Wakimoto.GeneralLinear`.

## Main definitions

* `TauCeti.CurrentAlgebra.IsTriangularFrame`: the Lie subalgebra `𝔫` acts simply transitively by
  strictly triangular vector fields.
* `TauCeti.CurrentAlgebra.IsTriangularFrame.oneForm`: the correcting one-cochain `φ`.
* `TauCeti.CurrentAlgebra.IsTriangularFrame.wakimotoCurrent`: the states `ρ x + φ x + c x`.

## Main results

* `TauCeti.CurrentAlgebra.IsTriangularFrame.constantCoeff_doubleContraction`: the double
  contraction at the origin is the trace form of `𝔭` on `L ⧸ 𝔭`.
* `TauCeti.CurrentAlgebra.IsTriangularFrame.isCompl_of_forall_mem_iff`: the stabilizer of the origin
  is complementary to `𝔫`.
* `TauCeti.CurrentAlgebra.IsTriangularFrame.isAffineCurrentMap_wakimotoCurrent`: the states
  `ρ x + φ x + c x` are affine currents, over a ring with torsion-free additive group.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  Theorem 5.6.8, for the existence of the correcting cochain, and Theorems 6.1.6 and 6.2.1, for the
  Wakimoto homomorphisms and the shift of the level. The proof there compares cohomology classes in
  a local Chevalley complex; the argument here determines the cochain from its contractions with the
  fields of `𝔫` and verifies its differential by an ideal stable under all derivations.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial TauCeti.BetaGamma

namespace TauCeti.CurrentAlgebra

variable {ι R L 𝔟 : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "O" => MvPolynomial ι R
local notation "F" => MvPolynomial (ι × (ℕ ⊕ ℕ)) R
local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)
local notation "d" => KaehlerDifferential.D R (MvPolynomial ι R)
local notation "𝓛[" D "]" =>
  Derivation.kaehlerLieDeriv D (Derivation.D_apply_algebraMap_eq_zero D)

/-- A Lie subalgebra `𝔫` of `L` is a **triangular frame** for an action `ρ` of `L` by polynomial
vector fields if it acts simply transitively, so that a basis of `𝔫` gives a basis of the vector
fields over the polynomials, and if the fields of its elements are strictly triangular for some
weights of the variables: the partial derivative by `x_j` of the coefficient of `∂/∂x_i` is zero
unless the weight of `x_j` is less than that of `x_i`. If the additive group of `R` is torsion-free,
this means that the coefficient involves only variables of weight less than that of `x_i`. -/
structure IsTriangularFrame (ρ : L →ₗ⁅R⁆ 𝒟) (𝔫 : LieSubalgebra R L) : Prop where
  /-- The vector fields of `𝔫` form a frame. -/
  bijective_liftBaseChange : Function.Bijective
    (((ρ : L →ₗ[R] 𝒟) ∘ₗ 𝔫.toSubmodule.subtype).liftBaseChange O)
  /-- The vector fields of `𝔫` are strictly triangular for some weights of the variables. -/
  exists_weight : ∃ w : ι → ℕ, ∀ x ∈ 𝔫, ∀ i j, w i ≤ w j → pderiv j (ρ x (X i)) = 0

namespace IsTriangularFrame

variable {ρ : L →ₗ⁅R⁆ Derivation R (MvPolynomial ι R) (MvPolynomial ι R)}
  {𝔫 𝔭 : LieSubalgebra R L}

/-- An ideal stable under a triangular frame, all of whose elements have constant coefficient zero,
is zero. -/
private theorem ideal_eq_bot [HasUniqueDiv R] (h : IsTriangularFrame ρ 𝔫) {J : Ideal O}
    (hJ : ∀ x ∈ 𝔫, ∀ p ∈ J, ρ x p ∈ J) (hJ0 : J ≤ RingHom.ker (constantCoeff (R := R) (σ := ι))) :
    J = ⊥ := by
  have hD (D : 𝒟) : ∀ p ∈ J, D p ∈ J := by
    obtain ⟨t, rfl⟩ := h.bijective_liftBaseChange.2 D
    induction t with
    | add t u ht hu => intro p hp; rw [map_add]; exact J.add_mem (ht p hp) (hu p hp)
    | tmul f n => exact fun p hp ↦ J.mul_mem_left f (hJ n n.property p hp)
  exact (Submodule.eq_bot_iff _).mpr fun p hp ↦
    eq_zero_of_mem_of_forall_pderiv_mem (S := J) (fun q hq i ↦ hD _ q hq)
      (fun r hr ↦ by simpa using hJ0 hr) hp

/-! ### The correcting one-forms -/

section Coframe

variable [Finite ι]

/-- A one-form is determined by its contractions with the fields of a triangular frame, which can be
prescribed: one-forms are the linear maps from `𝔫` to the polynomials. -/
def coframeEquiv (h : IsTriangularFrame ρ 𝔫) : Ω[O⁄R] ≃ₗ[O] (𝔫 →ₗ[R] O) :=
  (TensorProduct.lid O Ω[O⁄R]).symm ≪≫ₗ
    KaehlerDifferential.tensorKaehlerEquivDerivationHom R O O ≪≫ₗ
      (LinearEquiv.ofBijective _ h.bijective_liftBaseChange).symm.arrowCongr (.refl O O) ≪≫ₗ
        (LinearMap.liftBaseChangeEquiv O).symm

/-- The linear map attached to a one-form is its contraction with the fields of the frame. -/
@[simp]
theorem coframeEquiv_apply (h : IsTriangularFrame ρ 𝔫) (ω : Ω[O⁄R]) (x : 𝔫) :
    h.coframeEquiv ω x = (ρ x).liftKaehlerDifferential ω := by
  simp [coframeEquiv, LinearEquiv.arrowCongr_apply]

/-- One-forms with the same contractions with the fields of a triangular frame are equal. -/
theorem ext_form (h : IsTriangularFrame ρ 𝔫) {ω η : Ω[O⁄R]}
    (hω : ∀ x ∈ 𝔫, (ρ x).liftKaehlerDifferential ω = (ρ x).liftKaehlerDifferential η) : ω = η :=
  h.coframeEquiv.injective <| LinearMap.ext fun x ↦ by
    simpa only [coframeEquiv_apply] using hω x x.property

end Coframe

variable [Fintype ι]

/-- The fields of a triangular frame have no double contractions. -/
theorem doubleContraction_eq_zero (h : IsTriangularFrame ρ 𝔫) {x y : L} (hx : x ∈ 𝔫)
    (hy : y ∈ 𝔫) : (ρ x).doubleContraction (ρ y) = 0 :=
  h.exists_weight.elim fun w hw ↦
    Derivation.doubleContraction_eq_zero_of_triangular w (hw x hx) (hw y hy)

/-- The fields of a triangular frame have no anomaly. -/
theorem doubleContractionForm_eq_zero (h : IsTriangularFrame ρ 𝔫) {x y : L} (hx : x ∈ 𝔫)
    (hy : y ∈ 𝔫) : (ρ x).doubleContractionForm (ρ y) = 0 :=
  h.exists_weight.elim fun w hw ↦
    Derivation.doubleContractionForm_eq_zero_of_triangular w (hw x hx) (hw y hy)

/-- **The correcting one-cochain** of an action with a triangular frame `𝔫`, for a form `Φ`: the
one-form of `y` is determined by its contractions `tr (J_{ρ n} J_{ρ y}) - Φ(n, y)` with the fields
of the elements `n` of `𝔫`. -/
def oneForm (h : IsTriangularFrame ρ 𝔫) (Φ : LinearMap.BilinForm R L) : L →ₗ[R] Ω[O⁄R] :=
  (h.coframeEquiv.symm.toLinearMap.restrictScalars R) ∘ₗ
    LinearMap.lcomp R O (𝔫.incl : 𝔫 →ₗ[R] L) ∘ₗ
      (Derivation.doubleContraction.compl₁₂ (ρ : L →ₗ[R] 𝒟) (ρ : L →ₗ[R] 𝒟) -
        Φ.compr₂ (Algebra.linearMap R O)).flip

/-- The defining property of the correcting one-cochain. -/
theorem liftKaehlerDifferential_oneForm (h : IsTriangularFrame ρ 𝔫) (Φ : LinearMap.BilinForm R L)
    {x : L} (hx : x ∈ 𝔫) (y : L) :
    (ρ x).liftKaehlerDifferential (h.oneForm Φ y) =
      (ρ x).doubleContraction (ρ y) - C (Φ x y) := by
  rw [← h.coframeEquiv_apply _ ⟨x, hx⟩]
  simp [oneForm, MvPolynomial.algebraMap_eq]

/-- The fields of the frame need no correction if the form vanishes on `𝔫`. -/
theorem oneForm_eq_zero (h : IsTriangularFrame ρ 𝔫) {Φ : LinearMap.BilinForm R L}
    (hΦ : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, Φ x y = 0) {y : L} (hy : y ∈ 𝔫) : h.oneForm Φ y = 0 :=
  h.ext_form fun x hx ↦ by
    rw [h.liftKaehlerDifferential_oneForm Φ hx, h.doubleContraction_eq_zero hx hy, hΦ x hx y hy,
      map_zero, map_zero, sub_zero]

/-! ### The double contraction at the origin -/

/-- The values of the vector fields at the origin. -/
private def originValue (ρ : L →ₗ⁅R⁆ Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    L →ₗ[R] ι → R where
  toFun x i := constantCoeff (ρ x (X i))
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp [smul_eq_C_mul]

omit [Fintype ι] in
private theorem originValue_apply (x : L) (i : ι) :
    originValue ρ x i = constantCoeff (ρ x (X i)) := rfl

omit [Fintype ι] in
/-- The fields of a triangular frame take every value at the origin exactly once. -/
private theorem bijective_originValue [Finite ι] (h : IsTriangularFrame ρ 𝔫) :
    Function.Bijective (originValue ρ ∘ₗ 𝔫.toSubmodule.subtype) := by
  classical
  have := Fintype.ofFinite ι
  -- evaluation at the origin
  let e : O ⊗[R] 𝔫 →ₗ[R] 𝔫 :=
    (TensorProduct.lid R 𝔫).toLinearMap ∘ₗ (aeval (0 : ι → R)).toLinearMap.rTensor 𝔫
  have hcc (p : O) : aeval (0 : ι → R) p = constantCoeff p := by
    simp [aeval_zero]
  have he (p : O) (t : O ⊗[R] 𝔫) : e (p • t) = constantCoeff p • e t := by
    rw [LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply_smul, hcc, map_smul,
      LinearMap.comp_apply]
  have hv (t : O ⊗[R] 𝔫) (i : ι) : originValue ρ (e t : L) i = constantCoeff
      ((((ρ : L →ₗ[R] 𝒟) ∘ₗ 𝔫.toSubmodule.subtype).liftBaseChange O t) (X i)) := by
    induction t with
    | add t u ht hu =>
      simp only [originValue_apply] at ht hu
      simp [originValue_apply, ht, hu]
    | tmul q x => simp [e, originValue_apply, hcc, smul_eq_C_mul]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro n hn
    choose t ht using fun i : ι ↦ h.bijective_liftBaseChange.2 (pderiv i)
    have hsum : (1 : O) ⊗ₜ[R] n = ∑ i, ρ n (X i) • t i := by
      refine h.bijective_liftBaseChange.1 ?_
      simp only [map_sum, map_smul, ht, ← derivation_eq_sum_smul_pderiv]
      simp
    have := congrArg e hsum
    have hn' (i : ι) : constantCoeff (ρ n (X i)) = 0 := by
      simpa [originValue_apply] using congrFun hn i
    have he1 : e (1 ⊗ₜ n) = n := by simp [e]
    simpa only [he1, map_sum, he, hn', zero_smul, Finset.sum_const_zero] using this
  · intro u
    obtain ⟨t, ht⟩ := h.bijective_liftBaseChange.2 (mkDerivation R fun i ↦ C (u i))
    refine ⟨e t, funext fun i ↦ ?_⟩
    simpa [ht] using hv t i

omit [Fintype ι] in
/-- The stabilizer `𝔭` of the origin, formed by the elements whose fields vanish there, is
complementary to a triangular frame. -/
theorem isCompl_of_forall_mem_iff [Finite ι] (h : IsTriangularFrame ρ 𝔫)
    (h𝔭 : ∀ x, x ∈ 𝔭 ↔ ∀ i, constantCoeff (ρ x (X i)) = 0) :
    IsCompl 𝔫.toSubmodule 𝔭.toSubmodule := by
  have hv := bijective_originValue h
  refine ⟨Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_,
    codisjoint_iff.mpr (top_le_iff.mp fun x _ ↦ Submodule.mem_sup.mpr ?_)⟩
  · have h0 := (injective_iff_map_eq_zero _).mp hv.1 ⟨x, hx⟩ <| funext fun i ↦ by
      simpa [originValue_apply] using (h𝔭 x).mp hx' i
    exact congrArg Subtype.val h0
  · obtain ⟨n, hn⟩ := hv.2 (originValue ρ x)
    refine ⟨n, n.property, x - n, (h𝔭 _).mpr fun i ↦ ?_, add_sub_cancel _ _⟩
    rw [← originValue_apply, map_sub, ← hn, LinearMap.comp_apply, Submodule.subtype_apply,
      sub_self, Pi.zero_apply]

/-- **The double contraction at the origin.** If the Lie subalgebra `𝔭` is the stabilizer of the
origin, then the double contraction of the fields of two elements of `𝔭` has at the origin the value
of the trace form of `𝔭` on `L ⧸ 𝔭`, the tangent space at the origin. -/
theorem constantCoeff_doubleContraction (h : IsTriangularFrame ρ 𝔫)
    (h𝔭 : ∀ x, x ∈ 𝔭 ↔ ∀ i, constantCoeff (ρ x (X i)) = 0) (x y : 𝔭) :
    constantCoeff ((ρ x).doubleContraction (ρ y)) =
      LieModule.traceForm R 𝔭 (L ⧸ 𝔭.toLieSubmodule) x y := by
  classical
  have hc := h.isCompl_of_forall_mem_iff h𝔭
  have hc' : IsCompl 𝔭.toLieSubmodule.toSubmodule 𝔫.toSubmodule := by
    rw [LieSubalgebra.coe_toLieSubmodule]; exact hc.symm
  -- the quotient `L ⧸ 𝔭` is the tangent space at the origin, by the values of the fields there
  let E : (L ⧸ 𝔭.toLieSubmodule) ≃ₗ[R] ι → R :=
    (LieSubmodule.quotientEquivOfIsCompl 𝔭.toLieSubmodule 𝔫.toSubmodule hc').trans
      (.ofBijective _ (bijective_originValue h))
  have hE (v : L) : E (LieSubmodule.Quotient.mk v) = originValue ρ v := by
    rw [LinearEquiv.trans_apply, LieSubmodule.quotientEquivOfIsCompl_apply_mk,
      LinearEquiv.ofBijective_apply, LinearMap.comp_apply, Submodule.subtype_apply, ← sub_eq_zero,
      ← map_sub]
    ext i
    rw [originValue_apply, Pi.zero_apply]
    refine (h𝔭 _).mp ((LieSubalgebra.mem_toLieSubmodule _).mp
      ((Submodule.projectionOnto_apply_eq_zero_iff hc'.symm).mp ?_)) i
    rw [map_sub, Submodule.projectionOnto_apply_left, sub_self]
  let J (D : 𝒟) : (ι → R) →ₗ[R] ι → R := (D.jacobianMatrix.map constantCoeff).mulVecLin
  have hJ (z : 𝔭) : E.conj (LieModule.toEnd R 𝔭 (L ⧸ 𝔭.toLieSubmodule) z) = -J (ρ z) := by
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨q, rfl⟩ := E.surjective u
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ q
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, LieModule.toEnd_apply_apply,
      ← LieModuleHom.map_lie, LieSubalgebra.coe_bracket_of_module, LieSubmodule.Quotient.mk'_apply,
      LieSubmodule.Quotient.mk'_apply, hE, hE]
    have hz := (h𝔭 z).mp z.property
    ext i
    simp [J, originValue_apply, Derivation.commutator_apply, Matrix.mulVec,
      dotProduct, derivation_apply_eq_sum (ρ z) (ρ v (X i)), hz,
      derivation_apply_eq_sum (ρ v) (ρ z (X i))]
  rw [LieModule.traceForm_apply_apply, ← LinearMap.trace_conj' _ E, LinearEquiv.conj_comp, hJ, hJ,
    LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, ← Matrix.mulVecLin_mul,
    Matrix.trace_mulVecLin_eq, Derivation.doubleContraction_apply]
  simp [Matrix.trace, Matrix.mul_apply]

/-! ### The defects of the operator product expansion -/

section Currents

variable [LieRing 𝔟] [LieAlgebra R 𝔟]

/-- The defect of the double poles: the double pole of the states of `x` and `y`, plus `Φ(x, y)`. -/
private def pairingDefect (ρ : L →ₗ⁅R⁆ 𝒟) (φ : L →ₗ[R] Ω[O⁄R]) (c : L →ₗ[R] O ⊗[R] 𝔟)
    (Φ : LinearMap.BilinForm R L) (Ψ : LinearMap.BilinForm R 𝔟) (x y : L) : O :=
  (ρ x).liftKaehlerDifferential (φ y) + (ρ y).liftKaehlerDifferential (φ x) -
    (ρ x).doubleContraction (ρ y) - Ψ.baseChange O (c x) (c y) + C (Φ x y)

/-- The defect of the simple poles: the one-form of the simple pole of the states of `x` and `y`,
minus that of `[x, y]`. -/
private def formDefect (ρ : L →ₗ⁅R⁆ 𝒟) (φ : L →ₗ[R] Ω[O⁄R]) (c : L →ₗ[R] O ⊗[R] 𝔟)
    (Ψ : LinearMap.BilinForm R 𝔟) (x y : L) : Ω[O⁄R] :=
  𝓛[ρ x] (φ y) - 𝓛[ρ y] (φ x) + d ((ρ y).liftKaehlerDifferential (φ x)) -
    (ρ x).doubleContractionForm (ρ y) - couplingForm Ψ (c x) (c y) - φ ⁅x, y⁆

section Defect

variable {φ : L →ₗ[R] Ω[MvPolynomial ι R⁄R]} {c : L →ₗ[R] MvPolynomial ι R ⊗[R] 𝔟}
  {Φ : LinearMap.BilinForm R L} {Ψ : LinearMap.BilinForm R 𝔟}

/-- The defect of the double poles is invariant up to contractions of that of the simple poles. -/
private theorem apply_pairingDefect (hΦ : Φ.lieInvariant L) (hΨ : Ψ.lieInvariant 𝔟)
    (hΨs : Ψ.IsSymm)
    (hc : ∀ x y, c ⁅x, y⁆ =
      (ρ x).toLinearMap.rTensor 𝔟 (c y) - (ρ y).toLinearMap.rTensor 𝔟 (c x) + ⁅c x, c y⁆)
    (x y z : L) :
    ρ x (pairingDefect ρ φ c Φ Ψ y z) =
      pairingDefect ρ φ c Φ Ψ ⁅x, y⁆ z + pairingDefect ρ φ c Φ Ψ y ⁅x, z⁆ +
        (ρ z).liftKaehlerDifferential (formDefect ρ φ c Ψ x y) +
        (ρ y).liftKaehlerDifferential (formDefect ρ φ c Ψ x z) := by
  have h1 := hΨ.baseChange O (c x) (c y) (c z)
  have h2 := hΦ x y z
  have h3 (t u : O ⊗[R] 𝔟) := (LinearMap.BilinForm.isSymm_baseChange O hΨs).eq t u
  have h4 : ⁅ρ z, ρ y⁆ = -⁅ρ y, ρ z⁆ := (lie_skew _ _).symm
  have h5 := (ρ x).apply_doubleContraction (ρ y) (ρ z)
  have h6 (ω : Ω[O⁄R]) : (-⁅ρ y, ρ z⁆).liftKaehlerDifferential ω =
    -(⁅ρ y, ρ z⁆.liftKaehlerDifferential ω) := by
    simp only [← KaehlerDifferential.linearMapEquivDerivation_symm_apply, map_neg,
      LinearMap.neg_apply]
  simp only [pairingDefect, formDefect, map_add, map_sub, hc, LieHom.map_lie, h5,
    LinearMap.add_apply, LinearMap.sub_apply, liftKaehlerDifferential_couplingForm, h1, h2, map_neg,
    Derivation.liftKaehlerDifferential_kaehlerLieDeriv,
    Derivation.liftKaehlerDifferential_comp_D, h4, h6,
    LinearMap.BilinForm.derivation_baseChange_apply]
  rw [h3 (c y) ((ρ z).toLinearMap.rTensor 𝔟 (c x))]
  have h7 : ρ x (C (Φ y z)) = 0 := derivation_C _ _
  rw [h7]
  ring

private theorem pairingDefect_comm (hΦs : Φ.IsSymm) (hΨs : Ψ.IsSymm) (x y : L) :
    pairingDefect ρ φ c Φ Ψ x y = pairingDefect ρ φ c Φ Ψ y x := by
  have h := (LinearMap.BilinForm.isSymm_baseChange O hΨs).eq (c x) (c y)
  rw [pairingDefect, pairingDefect, Derivation.doubleContraction_comm, h, hΦs.eq x y]
  ring

private theorem pairingDefect_add_left (x y z : L) :
    pairingDefect ρ φ c Φ Ψ (x + y) z =
      pairingDefect ρ φ c Φ Ψ x z + pairingDefect ρ φ c Φ Ψ y z := by
  have h (ω : Ω[O⁄R]) : (ρ x + ρ y).liftKaehlerDifferential ω =
      (ρ x).liftKaehlerDifferential ω + (ρ y).liftKaehlerDifferential ω := by
    simp only [← KaehlerDifferential.linearMapEquivDerivation_symm_apply, map_add,
      LinearMap.add_apply]
  simp only [pairingDefect, map_add, LinearMap.add_apply, h]
  ring

/-- By construction, the double poles with the fields of the frame have no defect. -/
private theorem pairingDefect_eq_zero_of_mem (h : IsTriangularFrame ρ 𝔫)
    (hΦ𝔫 : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, Φ x y = 0) (hc𝔫 : ∀ x ∈ 𝔫, c x = 0) {n : L} (hn : n ∈ 𝔫) (z : L) :
    pairingDefect ρ (h.oneForm Φ) c Φ Ψ n z = 0 := by
  rw [pairingDefect, h.liftKaehlerDifferential_oneForm Φ hn, h.oneForm_eq_zero hΦ𝔫 hn, hc𝔫 n hn]
  simp

private theorem formDefect_add_swap (h : IsTriangularFrame ρ 𝔫) (hΨs : Ψ.IsSymm) (x y : L) :
    formDefect ρ φ c Ψ x y + formDefect ρ φ c Ψ y x = d (pairingDefect ρ φ c Φ Ψ x y) := by
  have h1 : couplingForm Ψ (c x) (c y) + couplingForm Ψ (c y) (c x) =
      d (Ψ.baseChange O (c x) (c y)) := h.ext_form fun z _ ↦ by
    rw [map_add, liftKaehlerDifferential_couplingForm, liftKaehlerDifferential_couplingForm,
      Derivation.liftKaehlerDifferential_comp_D, LinearMap.BilinForm.derivation_baseChange_apply,
      (LinearMap.BilinForm.isSymm_baseChange O hΨs).eq (c x)]
  have h2 : d (C (Φ x y)) = 0 := derivation_C _ _
  have h3 : φ ⁅y, x⁆ = -φ ⁅x, y⁆ := by rw [← lie_skew, map_neg]
  simp only [formDefect, pairingDefect, map_add, map_sub, ← h1, h2, h3,
    ← Derivation.doubleContractionForm_add_swap]
  abel

/-- **The defects vanish** as soon as the constant coefficients of the defect of the double poles
do, if the additive group of `R` is torsion-free. -/
private theorem pairingDefect_eq_zero_and_formDefect_eq_zero [HasUniqueDiv R]
    (h : IsTriangularFrame ρ 𝔫)
    (hΦ : Φ.lieInvariant L) (hΨ : Ψ.lieInvariant 𝔟) (hΨs : Ψ.IsSymm)
    (hc : ∀ x y, c ⁅x, y⁆ =
      (ρ x).toLinearMap.rTensor 𝔟 (c y) - (ρ y).toLinearMap.rTensor 𝔟 (c x) + ⁅c x, c y⁆)
    (hΦ𝔫 : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, Φ x y = 0) (hc𝔫 : ∀ x ∈ 𝔫, c x = 0)
    (h0 : ∀ x y, constantCoeff (pairingDefect ρ (h.oneForm Φ) c Φ Ψ x y) = 0) (x y : L) :
    pairingDefect ρ (h.oneForm Φ) c Φ Ψ x y = 0 ∧ formDefect ρ (h.oneForm Φ) c Ψ x y = 0 := by
  have key := apply_pairingDefect (φ := h.oneForm Φ) hΦ hΨ hΨs hc
  have hφ {n : L} (hn : n ∈ 𝔫) : h.oneForm Φ n = 0 := h.oneForm_eq_zero hΦ𝔫 hn
  have hP {n : L} (hn : n ∈ 𝔫) (z : L) := h.pairingDefect_eq_zero_of_mem (Ψ := Ψ) hΦ𝔫 hc𝔫 hn z
  -- the defect of the simple poles vanishes on `𝔫` by triangularity, hence, by `key`, if one of the
  -- arguments is in `𝔫`
  have hF {n n' : L} (hn : n ∈ 𝔫) (hn' : n' ∈ 𝔫) : formDefect ρ (h.oneForm Φ) c Ψ n n' = 0 := by
    simp [formDefect, hφ hn, hφ hn', hφ (𝔫.lie_mem hn hn'), hc𝔫 n hn,
      h.doubleContractionForm_eq_zero hn hn']
  have hF' {n : L} (hn : n ∈ 𝔫) (z : L) : formDefect ρ (h.oneForm Φ) c Ψ n z = 0 :=
    h.ext_form fun n' hn' ↦ by
      have := key n n' z
      rw [hP hn', hP (𝔫.lie_mem hn hn'), hP hn', hF hn hn'] at this
      simpa using this.symm
  -- by `key`, the defects of the double poles generate an ideal stable under `𝔫`, which is zero
  -- because its elements have constant coefficient zero
  have hP0 (y z : L) : pairingDefect ρ (h.oneForm Φ) c Φ Ψ y z = 0 := by
    have hJ : Ideal.span (Set.range fun p : L × L ↦
        pairingDefect ρ (h.oneForm Φ) c Φ Ψ p.1 p.2) = ⊥ := by
      refine h.ideal_eq_bot (fun n hn p hp ↦ (ρ n).apply_mem_of_mem_span le_rfl ?_ hp)
        (Ideal.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h0 p.1 p.2))
      rintro _ ⟨⟨y, z⟩, rfl⟩
      rw [key n y z, hF' hn, hF' hn, map_zero, map_zero, add_zero, add_zero]
      exact Ideal.add_mem _ (Ideal.subset_span ⟨(⁅n, y⁆, z), rfl⟩)
        (Ideal.subset_span ⟨(y, ⁅n, z⁆), rfl⟩)
    exact (Ideal.span_eq_bot.mp hJ) _ ⟨(y, z), rfl⟩
  refine ⟨hP0 x y, h.ext_form fun n hn ↦ ?_⟩
  have h1 := formDefect_add_swap (φ := h.oneForm Φ) (c := c) (Φ := Φ) h hΨs n x
  rw [hF' hn, hP0, map_zero, zero_add] at h1
  have := key x n y
  rw [hP0, hP0, hP0, h1] at this
  simpa using this.symm

end Defect

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- **The Wakimoto currents** `ρ x + φ x + c x` of an action `ρ` with a triangular frame, for a
correction `c` with values in currents `j`, and the correcting one-cochain `φ` of the form
`a • Φ`. -/
def wakimotoCurrent (h : IsTriangularFrame ρ 𝔫) (B : FormalVertexAxioms R W) (j : 𝔟 →ₗ[R] W)
    (c : L →ₗ[R] O ⊗[R] 𝔟) (Φ : LinearMap.BilinForm R L) (a : R) : L →ₗ[R] F ⊗[R] W :=
  wakimotoState B j ∘ₗ ((ρ : L →ₗ[R] 𝒟).prod (h.oneForm (a • Φ))).prod c

/-- The Wakimoto current of `x` is the state of `ρ x`, `φ x` and `c x`. -/
theorem wakimotoCurrent_apply (h : IsTriangularFrame ρ 𝔫) (B : FormalVertexAxioms R W)
    (j : 𝔟 →ₗ[R] W) (c : L →ₗ[R] O ⊗[R] 𝔟) (Φ : LinearMap.BilinForm R L) (a : R) (x : L) :
    h.wakimotoCurrent B j c Φ a x = wakimotoState B j ((ρ x, h.oneForm (a • Φ) x), c x) :=
  (rfl)

/-- The Wakimoto current of an element of the frame is the uncorrected lift of its vector field. -/
theorem wakimotoCurrent_of_mem (h : IsTriangularFrame ρ 𝔫) (B : FormalVertexAxioms R W)
    (j : 𝔟 →ₗ[R] W) {c : L →ₗ[R] O ⊗[R] 𝔟} {Φ : LinearMap.BilinForm R L} {a : R}
    (hΦ : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, a * Φ x y = 0) {x : L} (hx : x ∈ 𝔫) (hc : c x = 0) :
    h.wakimotoCurrent B j c Φ a x = derivationState (ρ x) ⊗ₜ[R] B.vacuum := by
  rw [wakimotoCurrent_apply, h.oneForm_eq_zero (by simpa using hΦ) hx, hc, wakimotoState_apply,
    map_zero, map_zero, add_zero, add_zero]

variable [HasUniqueDiv R] [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R ⊗[R] W)]
  {Φ : LinearMap.BilinForm R L} {Ψ : LinearMap.BilinForm R 𝔟} {a b : R}
  {B : FormalVertexAxioms R W} {j : 𝔟 →ₗ[R] W} {c : L →ₗ[R] MvPolynomial ι R ⊗[R] 𝔟}

/-- **The Wakimoto currents are affine currents.** Let `ρ` be an action of `L` by polynomial vector
fields with a triangular frame `𝔫`, and let `𝔭` be the stabilizer of the origin. Let `c` be a
correction of `ρ`, vanishing on `𝔫`, with values in affine currents `j` for the form `Ψ` at the
central value `b`, where `b Ψ` is invariant and symmetric. Let `Φ` be an invariant symmetric form on
`L` which vanishes on `𝔫`. If at the origin `a Φ` is on `𝔭` the sum of the trace form of `𝔭` on
`L ⧸ 𝔭` and of `b Ψ(c, c)`, then the states `ρ x + φ x + c x` are affine currents for `Φ` at the
central value `a`. The additive groups of `R` and of the space `F ⊗ W` of states are assumed to be
torsion-free; for `R` this is what allows the condition to be checked only at the origin. -/
theorem isAffineCurrentMap_wakimotoCurrent (h : IsTriangularFrame ρ 𝔫)
    (hj : IsAffineCurrentMap Ψ b B j) (h𝔭 : ∀ x, x ∈ 𝔭 ↔ ∀ i, constantCoeff (ρ x (X i)) = 0)
    (hΦ : (a • Φ).lieInvariant L) (hΦs : (a • Φ).IsSymm) (hΨ : (b • Ψ).lieInvariant 𝔟)
    (hΨs : (b • Ψ).IsSymm) (hc : ∀ x y, c ⁅x, y⁆ =
      (ρ x).toLinearMap.rTensor 𝔟 (c y) - (ρ y).toLinearMap.rTensor 𝔟 (c x) + ⁅c x, c y⁆)
    (hΦ𝔫 : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, a * Φ x y = 0) (hc𝔫 : ∀ x ∈ 𝔫, c x = 0)
    (hlevel : ∀ x y : 𝔭, a * Φ x y = LieModule.traceForm R 𝔭 (L ⧸ 𝔭.toLieSubmodule) x y +
      b * constantCoeff (Ψ.baseChange O (c x) (c y))) :
    IsAffineCurrentMap Φ a ((formalVertexAxioms (ι := ι)).tensorProduct B)
      (h.wakimotoCurrent B j c Φ a) := by
  have h𝔫𝔭 := h.isCompl_of_forall_mem_iff h𝔭
  have hb : (b • Ψ).baseChange O = b • Ψ.baseChange O := by
    ext x y; simp [smul_eq_C_mul]
  have hΦ𝔫' : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, (a • Φ) x y = 0 := by simpa using hΦ𝔫
  have hP {n : L} (hn : n ∈ 𝔫) (z : L) :
      pairingDefect ρ (h.oneForm (a • Φ)) c (a • Φ) (b • Ψ) n z = 0 :=
    h.pairingDefect_eq_zero_of_mem hΦ𝔫' hc𝔫 hn z
  -- the contractions with the fields of `𝔭` vanish at the origin
  have h𝔭' (x : 𝔭) (ω : Ω[O⁄R]) : constantCoeff ((ρ x).liftKaehlerDifferential ω) = 0 :=
    RingHom.mem_ker.mp <| (ρ x).liftKaehlerDifferential_mem_of_forall_X_mem
      (fun i ↦ RingHom.mem_ker.mpr ((h𝔭 x).mp x.property i)) ω
  have hlevel' (x y : 𝔭) : constantCoeff
      (pairingDefect ρ (h.oneForm (a • Φ)) c (a • Φ) (b • Ψ) x y) = 0 := by
    have := hlevel x y
    simp only [pairingDefect, map_add, map_sub, constantCoeff_C, h𝔭' x, h𝔭' y,
      h.constantCoeff_doubleContraction h𝔭, hb, LinearMap.smul_apply, smul_eq_mul, this,
      smul_eq_C_mul, map_mul]
    ring
  have h0 (x y : L) : constantCoeff
      (pairingDefect ρ (h.oneForm (a • Φ)) c (a • Φ) (b • Ψ) x y) = 0 := by
    obtain ⟨n, hn, p, hp, rfl⟩ := Submodule.mem_sup.mp (h𝔫𝔭.sup_eq_top ▸ Submodule.mem_top (x := x))
    obtain ⟨n', hn', p', hp', rfl⟩ :=
      Submodule.mem_sup.mp (h𝔫𝔭.sup_eq_top ▸ Submodule.mem_top (x := y))
    rw [pairingDefect_add_left, hP hn, zero_add, pairingDefect_comm hΦs hΨs,
      pairingDefect_add_left, hP hn', zero_add]
    exact hlevel' ⟨p', hp'⟩ ⟨p, hp⟩
  have key (x y : L) :=
    h.pairingDefect_eq_zero_and_formDefect_eq_zero hΦ hΨ hΨs hc hΦ𝔫' hc𝔫 h0 x y
  rw [← isAffineCurrentMap_smul_one_iff] at hj ⊢
  rw [wakimotoCurrent]
  refine isAffineCurrentMap_wakimotoState hj hc (fun x y ↦ ?_) fun x y ↦ ?_
  · have h2 := (key x y).2
    rw [formDefect, sub_eq_zero] at h2
    rw [one_smul]
    exact h2.symm
  · have h1 := (key x y).1
    rw [pairingDefect] at h1
    rw [one_smul, one_mul, map_neg]
    exact eq_neg_of_add_eq_zero_left h1

end Currents

end IsTriangularFrame

end TauCeti.CurrentAlgebra
