/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Representation by quadratic forms

This file defines both representation of values by a quadratic map and representation of one
quadratic map by another through an injective isometry.  It gives the latter relation its basic
reflexivity, transitivity, and equivalence-invariance API, from which anisotropy is read off as
an isometry invariant.

For scalar values, it defines the represented-unit value set, proves its square-class invariance
and unit-scaling equivariance (`mem_unitValueSet_smul_iff`) together with the invariance of
`Represents` under simultaneous unit scaling of form and target (`represents_smul_same_iff`),
and gives the criterion that, for a form with trivial radical,
representing a unit is equivalent to isotropy after adjoining the one-dimensional form with that
unit as its negative coefficient. A nondegenerate form has trivial radical by Mathlib's
`radical_eq_bot` theorem. Over any commutative ring, a form with an isotropic vector whose polar
pairing with some vector is a unit represents every scalar
(`QuadraticMap.represents_of_apply_eq_zero_of_isUnit_polar`).
A form over a field with trivial radical pairs every nonzero isotropic
vector with an isotropic partner of polar pairing one, so an isotropic form with trivial radical
contains such a pair, and then every vector outside the kernel of the polar form, isotropic or
not, has an isotropic partner of polar pairing one
(`QuadraticMap.exists_isotropic_polar_eq_one_of_polarBilin_ne_zero`). If the orthogonal sum of a
form with trivial radical and an anisotropic form
on a nonzero space is isotropic, the two summands therefore share a nonzero opposite value; for two
nondegenerate summands, the first with some unit value and the second on a nonzero space, isotropy
of the sum is equivalent to such a shared opposite unit value. These results provide the basic
bridge from value questions to isotropy questions, following Lam, *Introduction to Quadratic Forms
over Fields*, I.2.3 and I.3.5.

A nonzero polar form admits a pair `e, f` with `Q e ≠ 0` and `polar Q e f = 1`
(`QuadraticMap.exists_apply_ne_zero_and_polar_eq_one`). In dimension at least five,
`QuadraticMap.exists_apply_ne_zero_and_polar_eq_one_of_four_lt_rank` finds such a pair
orthogonal to a hyperbolic plane for the nondegenerate polar form and any extra vector.
For a nondegenerate polar form,
`QuadraticMap.exists_isotropic_forall_polar_eq` constructs an isotropic vector with prescribed
pairings against a finite independent family. The family must contain an isotropic member
orthogonal to the whole family whose prescribed pairing is nonzero. Taking the values `1, 0`
gives `QuadraticMap.exists_isotropic_polar_eq_one_and_polar_eq_zero`. In rank at least five,
`QuadraticMap.exists_isotropic_polar_eq_one_and_polar_eq_zero_and_polar_ne_zero` also
allows the partner to avoid a prescribed polar hyperplane. For two isotropic family members
orthogonal to the whole family,
`QuadraticMap.exists_hyperbolic_partners` gives mutually orthogonal isotropic partners.

An injective isometry identifies its source with the restriction of the target to its image.
Representation can only go up in rank (`QuadraticMap.IsRepresentedBy.finrank_le`). In equal finite
dimensions over a field, `QuadraticMap.IsRepresentedBy.equivalent_of_finrank_eq` upgrades
representation to equivalence via `LinearEquiv.ofInjectiveOfFinrankEq`. Over a field
in which `2` is invertible a finite-dimensional regular form splits off along any
isometry as an orthogonal summand, with regular complement when the ambient form is regular.
Representation is compatible with orthogonal sums, a zero orthogonal summand of the ambient form
does not help to represent a form with trivial radical, and over a domain the line `⟨a⟩` for
`a ≠ 0` is represented exactly when the scalar `a` is.
-/

public section

open _root_.QuadraticMap

namespace QuadraticMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A value `a : N` is represented by a quadratic map if it is the value of the map at a vector. -/
def Represents (Q : QuadraticMap R M N) (a : N) : Prop := ∃ v, Q v = a

/-- A quadratic map is represented by another if it admits an injective isometry into it. -/
def IsRepresentedBy {M' : Type*} [AddCommMonoid M'] [Module R M']
    (Q : QuadraticMap R M N) (Q' : QuadraticMap R M' N) : Prop :=
  ∃ f : Q →qᵢ Q', Function.Injective f

/-- Representation by a quadratic map is witnessed by an injective linear map preserving the
quadratic map. -/
theorem isRepresentedBy_iff {M' : Type*}
    [AddCommMonoid M'] [Module R M'] (Q : QuadraticMap R M N) (Q' : QuadraticMap R M' N) :
    Q.IsRepresentedBy Q' ↔
      ∃ f : M →ₗ[R] M', Function.Injective f ∧ ∀ x, Q' (f x) = Q x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.toLinearMap, hf, f.map_app⟩
  · rintro ⟨f, hf, hQ⟩
    exact ⟨⟨f, hQ⟩, hf⟩

/-- A quadratic map represented by a map on a finite-dimensional space of the same dimension
over a field is equivalent to it. -/
theorem IsRepresentedBy.equivalent_of_finrank_eq
    {K V W P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommMonoid P] [Module K P] [FiniteDimensional K W]
    {Q : QuadraticMap K V P} {Q' : QuadraticMap K W P} (h : Q.IsRepresentedBy Q')
    (hdim : Module.finrank K V = Module.finrank K W) : Q.Equivalent Q' := by
  obtain ⟨f, hf, hmap⟩ := (isRepresentedBy_iff Q Q').mp h
  refine ⟨IsometryEquiv.mk (LinearEquiv.ofInjectiveOfFinrankEq f hf hdim) fun x ↦ ?_⟩
  simpa only [LinearMap.toFun_eq_coe, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofInjectiveOfFinrankEq] using hmap x

/-- If a quadratic map is represented by a map on a finite module, over a ring with the strong rank
condition (for instance a field), then the rank of its module is at most that of the other one. -/
theorem IsRepresentedBy.finrank_le {M' : Type*} [AddCommMonoid M'] [Module R M']
    [StrongRankCondition R] [Module.Finite R M'] {Q : QuadraticMap R M N}
    {Q' : QuadraticMap R M' N} (h : Q.IsRepresentedBy Q') :
    Module.finrank R M ≤ Module.finrank R M' :=
  let ⟨f, hf⟩ := h
  LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

/-- The restriction of a quadratic map to a submodule is represented by the ambient map. -/
theorem restrict_isRepresentedBy (Q : QuadraticMap R M N)
    (U : Submodule R M) : (Q.restrict U).IsRepresentedBy Q :=
  (isRepresentedBy_iff _ _).mpr ⟨U.subtype, Subtype.coe_injective, fun _ ↦ rfl⟩

/-- An injective isometry identifies its source with the restriction of its target to its
image. -/
theorem Isometry.equivalent_restrict_range {M' : Type*} [AddCommMonoid M'] [Module R M']
    {Q : QuadraticMap R M N} {Q' : QuadraticMap R M' N} (f : Q →qᵢ Q')
    (hf : Function.Injective f) : Q.Equivalent (Q'.restrict (LinearMap.range f.toLinearMap)) :=
  ⟨{ toLinearEquiv := LinearEquiv.ofInjective f.toLinearMap hf
     map_app' x := by
       simpa only [QuadraticMap.restrict_apply, LinearEquiv.coe_toLinearMap,
         LinearMap.toFun_eq_coe, LinearEquiv.ofInjective_apply, Isometry.coe_toLinearMap] using
         f.map_app x }⟩

/-- The left factor of an orthogonal product is represented by the product. -/
theorem isRepresentedBy_prod_left (Q₁ : QuadraticMap R M N)
    {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂] (Q₂ : QuadraticMap R M₂ N) :
    Q₁.IsRepresentedBy (Q₁.prod Q₂) :=
  ⟨Isometry.inl Q₁ Q₂, LinearMap.inl_injective⟩

/-- The right factor of an orthogonal product is represented by the product. -/
theorem isRepresentedBy_prod_right (Q₁ : QuadraticMap R M N)
    {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂] (Q₂ : QuadraticMap R M₂ N) :
    Q₂.IsRepresentedBy (Q₁.prod Q₂) :=
  ⟨Isometry.inr Q₁ Q₂, LinearMap.inr_injective⟩

/-- Every quadratic map is represented by itself. -/
@[refl]
theorem IsRepresentedBy.refl (Q : QuadraticMap R M N) :
    Q.IsRepresentedBy Q :=
  ⟨QuadraticMap.Isometry.id Q, Function.injective_id⟩

/-- Representation of quadratic maps is transitive. -/
@[trans]
theorem IsRepresentedBy.trans
    {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    {Q₃ : QuadraticMap R M₃ N} (h₁₂ : Q₁.IsRepresentedBy Q₂)
    (h₂₃ : Q₂.IsRepresentedBy Q₃) : Q₁.IsRepresentedBy Q₃ := by
  obtain ⟨f, hf⟩ := h₁₂
  obtain ⟨g, hg⟩ := h₂₃
  exact ⟨g.comp f, hg.comp hf⟩

/-- Representations of the two factors give a representation of their orthogonal products. -/
theorem IsRepresentedBy.prod
    {M₁ M₂ M₃ M₄ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
    [AddCommMonoid M₄] [Module R M₄]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    {Q₃ : QuadraticMap R M₃ N} {Q₄ : QuadraticMap R M₄ N}
    (h₁₃ : Q₁.IsRepresentedBy Q₃) (h₂₄ : Q₂.IsRepresentedBy Q₄) :
    (Q₁.prod Q₂).IsRepresentedBy (Q₃.prod Q₄) := by
  obtain ⟨f, hf⟩ := h₁₃
  obtain ⟨g, hg⟩ := h₂₄
  exact ⟨f.prodMap g, (funext (Isometry.prodMap_apply f g) : ⇑(f.prodMap g) = Prod.map f g) ▸
    hf.prodMap hg⟩

/-- An equivalent quadratic map is represented by the other map. -/
theorem Equivalent.isRepresentedBy
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (h : Q₁.Equivalent Q₂) : Q₁.IsRepresentedBy Q₂ := by
  obtain ⟨e⟩ := h
  exact ⟨e.toIsometry, e.injective⟩

/-- A scalar represented by a represented quadratic map is represented by the ambient map. -/
theorem IsRepresentedBy.represents
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N} {a : N}
    (h : Q₁.IsRepresentedBy Q₂) (ha : Q₁.Represents a) : Q₂.Represents a := by
  obtain ⟨f, _⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨f x, (f.map_app x).trans hx⟩

/-- An isometry carries the existence of a vector of unit quadratic value to its target. -/
theorem Isometry.exists_isUnit_apply
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ R} {Q₂ : QuadraticMap R M₂ R}
    (f : Q₁ →qᵢ Q₂) (hQ₁ : ∃ v, IsUnit (Q₁ v)) : ∃ w, IsUnit (Q₂ w) := by
  obtain ⟨v, hv⟩ := hQ₁
  exact ⟨f v, by simpa only [f.map_app] using hv⟩

/-- An ambient quadratic map is isotropic when it represents an isotropic quadratic map. -/
theorem IsRepresentedBy.not_anisotropic
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (h : Q₁.IsRepresentedBy Q₂) (hQ₁ : ¬ Q₁.Anisotropic) : ¬ Q₂.Anisotropic := by
  obtain ⟨f, hf⟩ := h
  rw [QuadraticMap.not_anisotropic_iff_exists] at hQ₁ ⊢
  obtain ⟨x, hx, hQx⟩ := hQ₁
  exact ⟨f x, fun hzero ↦ hx (hf (by simpa using hzero)), (f.map_app x).trans hQx⟩

/-- Anisotropy is an invariant of isometry. -/
theorem Equivalent.anisotropic_iff
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N} (h : Q₁.Equivalent Q₂) :
    Q₁.Anisotropic ↔ Q₂.Anisotropic :=
  ⟨fun h₁ => not_not.mp fun h₂ => h.symm.isRepresentedBy.not_anisotropic h₂ h₁,
    fun h₂ => not_not.mp fun h₁ => h.isRepresentedBy.not_anisotropic h₁ h₂⟩

/-- Replacing either quadratic map by an equivalent one preserves representation. -/
theorem Equivalent.isRepresentedBy_congr
    {M₁ M₂ M₃ M₄ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
    [AddCommMonoid M₄] [Module R M₄]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    {Q₃ : QuadraticMap R M₃ N} {Q₄ : QuadraticMap R M₄ N}
    (h₁₂ : Q₁.Equivalent Q₂) (h₃₄ : Q₃.Equivalent Q₄) :
    Q₁.IsRepresentedBy Q₃ ↔ Q₂.IsRepresentedBy Q₄ :=
  ⟨fun h ↦ h₁₂.symm.isRepresentedBy.trans (h.trans h₃₄.isRepresentedBy),
    fun h ↦ h₁₂.isRepresentedBy.trans (h.trans h₃₄.symm.isRepresentedBy)⟩

/-- Every quadratic map represents zero. -/
@[simp]
theorem represents_zero (Q : QuadraticMap R M N) : Represents Q 0 :=
  ⟨0, Q.map_zero⟩

/-- Representation is the same as membership in the range of the quadratic map. -/
theorem represents_iff (Q : QuadraticMap R M N) (a : N) :
    Represents Q a ↔ a ∈ Set.range Q :=
  Iff.rfl

/-- The set of represented units of a scalar-valued quadratic map.

This is the classical value set `D(Q)` over a field; over a general commutative semiring it is
the set of units represented by `Q`, rather than the full value set. -/
def unitValueSet (Q : QuadraticMap R M R) : Set Rˣ :=
  {a | Represents Q (a : R)}

/-- Membership in `unitValueSet` is representation of the underlying scalar. -/
@[simp]
theorem mem_unitValueSet {Q : QuadraticMap R M R} {a : Rˣ} :
    a ∈ unitValueSet Q ↔ Represents Q (a : R) :=
  Iff.rfl

/-- Representation is preserved by an isometric equivalence of quadratic maps. -/
theorem IsometryEquiv.represents_iff
    {M₁ M₂ N : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N]
    [Module R M₁] [Module R M₂] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (a : N) :
    Represents Q₁ a ↔ Represents Q₂ a := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, (e.map_app v).trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨e.symm v, (e.symm.map_app v).trans hv⟩

/-- Equivalent quadratic forms have the same represented-unit value set. -/
theorem Equivalent.unitValueSet_eq
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂]
    {Q₁ : QuadraticMap R M₁ R} {Q₂ : QuadraticMap R M₂ R}
    (h : Q₁.Equivalent Q₂) : unitValueSet Q₁ = unitValueSet Q₂ := by
  obtain ⟨e⟩ := h
  ext a
  rw [mem_unitValueSet, mem_unitValueSet]
  exact e.represents_iff a

/-- A quadratic map that represents `1` represents each of its similarity factors: if
`c • Q ≅ Q`, then `Q` represents `c`. -/
theorem represents_of_smul_equivalent {Q : QuadraticMap R M R} (h₁ : Represents Q 1) {c : R}
    (h : (c • Q).Equivalent Q) : Represents Q c := by
  obtain ⟨e⟩ := h
  obtain ⟨v, hv⟩ := h₁
  exact (e.represents_iff c).mp ⟨v, by simp [hv]⟩

/-- The sum of a value represented by the first factor and a value represented by the second is
represented by their orthogonal sum. -/
theorem Represents.prod
    {M₁ M₂ P : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid P]
    [Module R M₁] [Module R M₂] [Module R P]
    {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} {a b : P}
    (h₁ : Represents Q₁ a) (h₂ : Represents Q₂ b) :
    Represents (Q₁.prod Q₂) (a + b) := by
  obtain ⟨v, hv⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  exact ⟨(v, w), by simp [QuadraticMap.prod_apply, hv, hw]⟩

/-- If one factor represents a nonzero value `a` and the other represents `-a`, then their
orthogonal product is isotropic. -/
theorem not_anisotropic_prod_of_represents_neg
    {M₁ M₂ P : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommGroup P]
    [Module R M₁] [Module R M₂] [Module R P]
    {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P} {a : P}
    (h₁ : Represents Q₁ a) (h₂ : Represents Q₂ (-a)) (ha : a ≠ 0) :
    ¬(Q₁.prod Q₂).Anisotropic := by
  obtain ⟨v, hv⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  intro h
  have hvw := h (v, w) (by rw [QuadraticMap.prod_apply, hv, hw, add_neg_cancel])
  exact ha (by rw [← hv, (Prod.mk_eq_zero.mp hvw).1, map_zero])

/-- Representing a value is preserved after multiplying it by the square of any scalar. -/
theorem Represents.smul_mul_self
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {Q : QuadraticMap R M N} {a : N}
    (h : Represents Q a) (b : R) : Represents Q ((b * b) • a) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨b • v, by rw [Q.map_smul, hv]⟩

/-- Representation is invariant under multiplication by the square of a unit. -/
@[simp] theorem represents_smul_mul_self_iff
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (Q : QuadraticMap R M N) (a : N) (b : Rˣ) :
    Represents Q (((b : R) * b) • a) ↔ Represents Q a := by
  constructor
  · intro h
    simpa [smul_smul, mul_assoc, mul_comm, mul_left_comm] using
      h.smul_mul_self (↑(b⁻¹ : Rˣ) : R)
  · exact fun h => h.smul_mul_self (b : R)

/-- Multiplying a represented scalar by the square of a unit preserves representation. -/
@[simp] theorem represents_mul_sq_iff (Q : QuadraticMap R M R) (a : R)
    (b : Rˣ) :
    Represents Q (a * (b : R) ^ 2) ↔ Represents Q a := by
  simpa [smul_eq_mul, pow_two, mul_comm] using
    (represents_smul_mul_self_iff Q a b)

/-- Membership in `unitValueSet` is invariant under multiplication by a unit square. -/
theorem mem_unitValueSet_mul_sq_iff (Q : QuadraticMap R M R) (a b : Rˣ) :
    (a * b ^ 2) ∈ unitValueSet Q ↔ a ∈ unitValueSet Q := by
  simpa only [mem_unitValueSet, Units.val_mul, Units.val_pow_eq_pow_val] using
    (represents_mul_sq_iff Q (a : R) b)

/-- Scaling a quadratic map and the target value by the same scalar preserves representation. -/
theorem Represents.smul_same {S M N : Type*} [Monoid S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [DistribMulAction S N] [SMulCommClass S R N]
    {Q : QuadraticMap R M N} {a : N} (h : Represents Q a) (c : S) :
    Represents (c • Q) (c • a) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by rw [smul_apply, hv]⟩

/-- Scaling a quadratic map and the target value by the same unit gives an equivalent
representation condition. -/
@[simp]
theorem represents_smul_same_iff {S M N : Type*} [Monoid S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [DistribMulAction S N] [SMulCommClass S R N]
    {c : S} (hc : IsUnit c) (Q : QuadraticMap R M N) (a : N) :
    Represents (c • Q) (c • a) ↔ Represents Q a := by
  simp only [Represents, smul_apply, hc.smul_left_cancel]

/-- Scaling a scalar-valued quadratic map by a unit `c` shifts its represented-unit value set by
multiplication by `c`. -/
theorem mem_unitValueSet_smul_iff (Q : QuadraticMap R M R) (c a : Rˣ) :
    a ∈ unitValueSet ((c : R) • Q) ↔ c⁻¹ * a ∈ unitValueSet Q := by
  have ha : (a : R) = (c : R) • ((c⁻¹ * a : Rˣ) : R) := by simp [smul_eq_mul]
  rw [mem_unitValueSet, mem_unitValueSet, ha]
  exact represents_smul_same_iff c.isUnit Q _

/-- Over a semifield, scaling a quadratic form by a nonzero scalar `c` represents `a` if and only
if the unscaled form represents `c⁻¹ * a`. -/
theorem represents_smul_iff {K V : Type*} [Semifield K] [AddCommMonoid V]
    [Module K V] {Q : QuadraticForm K V} {c : K} (hc : c ≠ 0) (a : K) :
    Represents (c • Q) a ↔ Represents Q (c⁻¹ * a) := by
  have ha : a = c • (c⁻¹ * a) := by simp [smul_eq_mul, mul_inv_cancel_left₀ hc]
  conv_lhs => rw [ha]
  exact represents_smul_same_iff hc.isUnit Q (c⁻¹ * a)

/-- Over a semifield, a quadratic form representing a nonzero scalar `a` represents every `b` for
which `b / a` is a square. -/
theorem Represents.of_isSquare_div {K V : Type*} [Semifield K] [AddCommMonoid V]
    [Module K V] {Q : QuadraticForm K V} {a b : K}
    (h : Represents Q a) (ha : a ≠ 0) (hab : IsSquare (b / a)) : Represents Q b := by
  obtain ⟨r, hr⟩ := hab
  simpa only [← hr, smul_eq_mul, div_mul_cancel₀ b ha] using h.smul_mul_self r

/-- A zero orthogonal summand does not help to represent a form with trivial radical: such a
form represented by `Q ⊥ 0` is already represented by `Q`. -/
theorem IsRepresentedBy.of_prod_zero {R M₁ M₂ M₃ P : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup P] [Module R P] {Q₁ : QuadraticMap R M₁ P} {Q : QuadraticMap R M₂ P}
    (hQ₁ : Q₁.radical = ⊥) (h : Q₁.IsRepresentedBy (Q.prod (0 : QuadraticMap R M₃ P))) :
    Q₁.IsRepresentedBy Q := by
  obtain ⟨f, -⟩ := h
  exact ⟨(Isometry.fst M₃ Q).comp f,
    ((Isometry.fst M₃ Q).comp f).injective_of_radical_eq_bot hQ₁⟩

/-- The line `⟨a⟩`, the form `t ↦ a t²` on `R`, is represented by a quadratic form over a domain
exactly when the form represents the nonzero scalar `a`. -/
theorem isRepresentedBy_smul_sq_iff {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V]
    [Module R V] (Q : QuadraticForm R V) {a : R} (ha : a ≠ 0) :
    (a • sq : QuadraticForm R R).IsRepresentedBy Q ↔ Represents Q a := by
  refine ⟨fun h ↦ h.represents ⟨1, by simp⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  -- `t ↦ t • x` is an isometry from `⟨a⟩`, injective because `⟨a⟩` is regular.
  let f : (a • sq : QuadraticForm R R) →qᵢ Q :=
    ⟨LinearMap.toSpanSingleton R V x, fun t ↦ by simp [QuadraticMap.map_smul, hx, mul_comm]⟩
  exact ⟨f, f.injective_of_radical_eq_bot (nondegenerate_smul_sq ha).radical_eq_bot⟩

/-- A quadratic form with an isotropic vector `x` whose polar pairing with some vector `y` is a
unit represents every scalar: if `b_Q(x, y) = u`, then `Q((c - Q(y)) u⁻¹ x + y) = c`. -/
theorem represents_of_apply_eq_zero_of_isUnit_polar {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (Q : QuadraticForm R V) {x y : V} (hx : Q x = 0) (hxy : IsUnit (polar Q x y))
    (c : R) : Represents Q c := by
  obtain ⟨u, hu⟩ := hxy
  exact ⟨((c - Q y) * ↑u⁻¹) • x + y, by
    simp [QuadraticMap.map_add, QuadraticMap.map_smul, polar_smul_left, hx, ← hu, mul_assoc]⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **A finite-dimensional regular form splits off along an isometry.** Over a field in which `2`
is invertible, if `f` is an isometry from a finite-dimensional regular form `Q₁` into `Q`, then
`Q ≅ Q₁ ⊥ Q|_P`, where `P` is the orthogonal complement of the image of `f`. -/
theorem Isometry.equivalent_prod_restrict_orthogonal [Invertible (2 : K)]
    {V₁ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    {Q : QuadraticForm K V} {Q₁ : QuadraticForm K V₁} (f : Q₁ →qᵢ Q) (hQ₁ : Q₁.Nondegenerate) :
    Q.Equivalent (Q₁.prod (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (LinearMap.range f.toLinearMap)))) := by
  obtain ⟨e⟩ := f.equivalent_restrict_range (f.injective_of_radical_eq_bot hQ₁.radical_eq_bot)
  exact ⟨(IsometryEquiv.prodRestrictOrthogonal Q _
    (e.nondegenerate_iff.mp hQ₁).isCompl_orthogonal).symm.trans
      (e.symm.prod (IsometryEquiv.refl _))⟩

/-- **A represented finite-dimensional regular form splits off.** Over a field in which `2` is
invertible, if a finite-dimensional regular form `Q₁` is represented by a regular form `Q`, then
`Q ≅ Q₁ ⊥ Q|_P` for a subspace `P` on which `Q` is regular, namely the orthogonal complement of
the image of `Q₁`. -/
theorem IsRepresentedBy.exists_equivalent_prod [Invertible (2 : K)]
    {V₁ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    {Q : QuadraticForm K V} {Q₁ : QuadraticForm K V₁} (h : Q₁.IsRepresentedBy Q)
    (hQ₁ : Q₁.Nondegenerate) (hQ : Q.Nondegenerate) :
    ∃ P : Submodule K V, (Q.restrict P).Nondegenerate ∧ Q.Equivalent (Q₁.prod (Q.restrict P)) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨e⟩ := f.equivalent_restrict_range hf
  exact ⟨_, hQ.nondegenerate_restrict_orthogonal (e.nondegenerate_iff.mp hQ₁),
    f.equivalent_prod_restrict_orthogonal hQ₁⟩

/-- For a quadratic form with trivial radical, every nonzero isotropic vector `x` has an
isotropic partner `y` with `polar Q x y = 1`, so that `x, y` is a hyperbolic pair. -/
theorem exists_isotropic_polar_eq_one_of_radical_eq_bot
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) {x : V} (hx : x ≠ 0) (hxQ : Q x = 0) :
    ∃ y : V, Q y = 0 ∧ polar Q x y = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, polar Q x w ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    have hxrad : x ∈ Q.radical := by
      rw [mem_radical_iff']
      refine ⟨hxQ, fun z ↦ ?_⟩
      rw [QuadraticMap.map_add Q, hxQ, h z, zero_add, add_zero]
    rw [hQ] at hxrad
    exact hxrad
  let z := (polar Q x w)⁻¹ • w
  have hxz : polar Q x z = 1 := by simp [z, polar_smul_right, hw]
  refine ⟨z - Q z • x, ?_, ?_⟩
  · simp [apply_sub_smul_of_apply_eq_zero hxQ, polar_comm Q z x, hxz]
  · simp [polar_sub_right, polar_smul_right, polar_self, hxQ, hxz]

/-- A quadratic form with nonzero polar form has a vector of nonzero norm pairing to one
with some vector. -/
theorem exists_apply_ne_zero_and_polar_eq_one {Q : QuadraticForm K V} (hB : Q.polarBilin ≠ 0) :
    ∃ e f : V, Q e ≠ 0 ∧ polar Q e f = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, Q.polarBilin x ≠ 0 := DFunLike.ne_iff.mp hB
  obtain ⟨y, hxy⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self K) hx 1
  rw [polarBilin_apply_apply] at hxy
  by_cases hQx : Q x = 0
  · by_cases hQy : Q y = 0
    · refine ⟨x + y, y, by rw [QuadraticMap.map_add (⇑Q), hQx, hQy, hxy]; simp, ?_⟩
      rw [polar_add_left, hxy, polar_self, hQy, smul_zero, add_zero]
    · exact ⟨y, x, hQy, by rw [polar_comm, hxy]⟩
  · exact ⟨x, y, hQx, hxy⟩

/-- In dimension greater than four, suppose the polar form is nondegenerate and
`x` is self-orthogonal but not orthogonal to `y`. In the common orthogonal complement
of `x`, `y` and any third vector `u`, there is a pair with polar pairing one whose first
member is nonsingular. No finite-dimensionality or characteristic assumption is needed. -/
theorem exists_apply_ne_zero_and_polar_eq_one_of_four_lt_rank {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hV : 4 < Module.rank K V) (u : V) {x y : V}
    (hxx : polar Q x x = 0) (hxy : polar Q x y ≠ 0) :
    ∃ a b : V, polar Q u a = 0 ∧ polar Q u b = 0 ∧ polar Q x a = 0 ∧ polar Q x b = 0 ∧
      polar Q y a = 0 ∧ polar Q y b = 0 ∧ Q a ≠ 0 ∧ polar Q a b = 1 := by
  let P := Submodule.span K {x, y}
  let S := Submodule.span K {u, x, y}
  let T := S.orthogonalBilin Q.polarBilin
  have mem (a : V) : a ∈ T ↔ polar Q u a = 0 ∧ polar Q x a = 0 ∧ polar Q y a = 0 := by
    simp [T, S, Submodule.mem_orthogonalBilin_span]
  -- A fourth equation cuts S down to the nondegenerate plane P.
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[K] K, ∀ a ∈ S, φ a = 0 → a ∈ P := by
    by_cases hu : u ∈ P
    · refine ⟨0, fun a ha _ ↦ ?_⟩
      obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp ha
      exact P.add_mem (P.smul_mem c hu) hz
    obtain ⟨φ, huφ, hP⟩ := Submodule.exists_le_ker_of_notMem hu
    refine ⟨φ, fun a ha h ↦ ?_⟩
    obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp ha
    have hφz := LinearMap.mem_ker.mp (hP hz)
    rw [map_add, map_smul, hφz, add_zero, smul_eq_mul] at h
    rwa [(mul_eq_zero.mp h).resolve_right huφ, zero_smul, zero_add]
  have hT : (Q.restrict T).polarBilin ≠ 0 := by
    intro h
    -- If the restriction vanishes, its whole domain lies in the polar kernel.
    have : Module.Finite K S := Module.Finite.span_of_finite K (by simp)
    have hTS : T ≤ S := by
      have hker := Q.ker_polarBilin_restrict_orthogonal S
      rw [h, LinearMap.ker_zero, LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1,
        sup_bot_eq] at hker
      exact Submodule.comap_subtype_eq_top.mp hker.symm
    -- The four equations have a nonzero solution, but P meets T trivially.
    let F : V →ₗ[K] Fin 4 → K := LinearMap.pi ![Q.polarBilin u, Q.polarBilin x, Q.polarBilin y, φ]
    obtain ⟨a, -, ha, ha₀⟩ := Submodule.exists_mem_ker_ne_zero_of_rank_lt (V := ⊤) (f := F)
      (n := 4) (by simpa using hV) (F.rank_le_range.trans (by simp))
    obtain ⟨hu, hx, hy, hφa⟩ :
        polar Q u a = 0 ∧ polar Q x a = 0 ∧ polar Q y a = 0 ∧ φ a = 0 := by
      simpa [F, funext_iff, LinearMap.pi_apply, Fin.forall_fin_succ, polarBilin_apply_apply]
        using (LinearMap.mem_ker.mp ha)
    have haT := (mem a).mpr ⟨hu, hx, hy⟩
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp (hφ a (hTS haT) hφa)
    have hd : d = 0 := by simpa [polar_add_right, polar_smul_right, hxx, hxy] using hx
    have hc : c = 0 := by simpa [hd, polar_smul_right, polar_comm Q y x, hxy] using hy
    exact ha₀ (by simp [hc, hd])
  obtain ⟨a, b, ha, hab⟩ := exists_apply_ne_zero_and_polar_eq_one hT
  obtain ⟨hua, hxa, hya⟩ := (mem a).mp a.property
  obtain ⟨hub, hxb, hyb⟩ := (mem b).mp b.property
  rw [QuadraticMap.restrict_apply] at ha
  rw [← polarBilin_apply_apply, polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
    polarBilin_apply_apply] at hab
  exact ⟨a, b, hua, hub, hxa, hxb, hya, hyb, ha, hab⟩

/-- **Prescribed polar pairings for an isotropic vector.** Suppose the polar form is
nondegenerate and `v` is a finite independent family. If `v i` is isotropic and orthogonal to
the family, any prescribed pairings that are nonzero at `i` are realized by an isotropic vector. -/
theorem exists_isotropic_forall_polar_eq {Q : QuadraticForm K V} (hB : Q.polarBilin.Nondegenerate)
    {ι : Type*} [Finite ι] {v : ι → V} (hv : LinearIndependent K v) (i : ι) (hi : Q (v i) = 0)
    (hp : ∀ j, polar Q (v j) (v i) = 0) (c : ι → K) (hc : c i ≠ 0) :
    ∃ w, Q w = 0 ∧ ∀ j, polar Q (v j) w = c j := by
  obtain ⟨t, ht⟩ := hB.1.exists_forall_apply_eq hv c
  simp only [polarBilin_apply_apply] at ht
  -- Translating along `v i` preserves all pairings and changes the norm with slope `c i`.
  refine ⟨t - (Q t / c i) • v i, ?_, fun j ↦ ?_⟩
  · simp [apply_sub_smul_of_apply_eq_zero hi, polar_comm Q t (v i), ht, div_mul_cancel₀ _ hc]
  · simp [polar_sub_right, polar_smul_right, hp, ht]

/-- Two isotropic members of a finite independent family, each polar-orthogonal to the
whole family, have mutually orthogonal isotropic partners dual to them. When the indices
coincide one partner suffices for both. -/
theorem exists_hyperbolic_partners {Q : QuadraticForm K V} (hB : Q.polarBilin.Nondegenerate)
    {ι : Type*} [Finite ι] [DecidableEq ι] {v : ι → V} (hv : LinearIndependent K v)
    (i j : ι) (hi : Q (v i) = 0) (hj : Q (v j) = 0)
    (hpi : ∀ k, polar Q (v k) (v i) = 0) (hpj : ∀ k, polar Q (v k) (v j) = 0) :
    ∃ x y : V, Q x = 0 ∧ Q y = 0 ∧ polar Q x y = 0 ∧
      (∀ k, polar Q (v k) x = if k = i then 1 else 0) ∧
      (∀ k, polar Q (v k) y = if k = j then 1 else 0) := by
  obtain ⟨x, hQx, hx⟩ := exists_isotropic_forall_polar_eq hB hv i hi hpi
    (fun k ↦ if k = i then 1 else 0) (by simp)
  by_cases hij : i = j
  · subst j
    exact ⟨x, x, hQx, hQx, by simp [polar_self, hQx], hx, hx⟩
  obtain ⟨y, hQy, hy⟩ := exists_isotropic_forall_polar_eq hB hv j hj hpj
    (fun k ↦ if k = j then 1 else 0) (by simp)
  -- Translating y along v i kills its pairing with x and preserves its norm and coordinates.
  refine ⟨x, y - polar Q x y • v i, hQx, ?_, ?_, hx, fun k ↦ ?_⟩
  · simp [apply_sub_smul_of_apply_eq_zero hi, hQy, polar_comm Q y (v i), hy, hij]
  · simp [polar_sub_right, polar_smul_right, polar_comm Q x (v i), hx]
  · simp [polar_sub_right, polar_smul_right, hpi, hy]

/-- **A singular partner orthogonal to a given vector.** Let the polar form `B` of `Q` be
nondegenerate, let `u` be singular, and let `x` be orthogonal to `u` and linearly independent of
it. Then some singular vector `s` satisfies `B u s = 1` and `B x s = 0`. -/
theorem exists_isotropic_polar_eq_one_and_polar_eq_zero {Q : QuadraticForm K V}
    (hQ : (polarBilin Q).Nondegenerate) {u x : V} (hu : Q u = 0) (hux : polar Q u x = 0)
    (hli : LinearIndependent K ![u, x]) :
    ∃ s, Q s = 0 ∧ polar Q u s = 1 ∧ polar Q x s = 0 := by
  obtain ⟨s, hs, h⟩ := exists_isotropic_forall_polar_eq hQ hli 0 (by simpa using hu) (by
    intro j
    fin_cases j <;> simp [polar_self, hu, polar_comm Q x u, hux]) ![1, 0] (by simp)
  exact ⟨s, hs, by simpa [Fin.forall_fin_succ] using h⟩

/-- **A singular partner avoiding a second polar hyperplane.** Suppose the polar form is
nondegenerate and the rank exceeds four. Let `x` be singular and orthogonal to `u`.
If neither `x` nor `y` is a multiple of `u`, then `x` has a singular partner orthogonal to `u`
but not to `y`. The vector `u` may be zero, and `y` need not be singular or orthogonal to `u`. -/
theorem exists_isotropic_polar_eq_one_and_polar_eq_zero_and_polar_ne_zero
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (hV : 4 < Module.rank K V)
    {u x y : V} (hx : Q x = 0) (hux : polar Q u x = 0) (hxu : x ∉ K ∙ u) (hyu : y ∉ K ∙ u) :
    ∃ z, Q z = 0 ∧ polar Q x z = 1 ∧ polar Q u z = 0 ∧ polar Q y z ≠ 0 := by
  obtain ⟨v, huv, hxv, hyv⟩ :=
    hQ.1.exists_apply_eq_zero_and_apply_ne_zero_and_apply_ne_zero hxu hyu
  simp only [polarBilin_apply_apply] at huv hxv hyv
  let w := (polar Q x v)⁻¹ • v
  have huw : polar Q u w = 0 := by simp [w, polar_smul_right, huv]
  have hxw : polar Q x w = 1 := by simp [w, polar_smul_right, hxv]
  have hyw : polar Q y w ≠ 0 := by simp [w, polar_smul_right, hxv, hyv]
  by_contra! h
  -- If every singular partner is orthogonal to y, correcting t along x determines B y t.
  have key (t : V) (hu : polar Q u t = 0) (ht : polar Q x t = 1) :
      polar Q y t = Q t * polar Q y x := by
    have hQt : Q (t - Q t • x) = 0 := by
      simp [apply_sub_smul_of_apply_eq_zero hx, polar_comm Q t x, ht]
    simpa [polar_sub_right, polar_smul_right, sub_eq_zero] using h _ hQt
      (by simp [polar_sub_right, polar_smul_right, polar_self, hx, ht])
      (by simp [polar_sub_right, polar_smul_right, hu, hux])
  have hw := key w huw hxw
  -- Translating w by a vector in the common orthogonal complement gives the same identity
  -- there. Polarizing along a pair with pairing one forces B y x to vanish.
  have aux (t : V) (hu : polar Q u t = 0) (ht : polar Q x t = 0) (hw' : polar Q w t = 0) :
      polar Q y t = Q t * polar Q y x := by
    have heq := key (w + t)
      (by simp [polar_add_right, huw, hu]) (by simp [polar_add_right, hxw, ht])
    simp only [polar_add_right, QuadraticMap.map_add (⇑Q), hw', add_zero] at heq
    linear_combination heq - hw
  obtain ⟨a, b, hua, hub, hxa, hxb, hwa, hwb, -, hab⟩ :=
    exists_apply_ne_zero_and_polar_eq_one_of_four_lt_rank hQ hV u
      (by simp [polar_self, hx]) (hxw.trans_ne one_ne_zero)
  have heq := aux (a + b) (by simp [polar_add_right, hua, hub])
    (by simp [polar_add_right, hxa, hxb]) (by simp [polar_add_right, hwa, hwb])
  simp only [polar_add_right, QuadraticMap.map_add (⇑Q), hab] at heq
  have hyx : polar Q y x = 0 := by
    linear_combination aux a hua hxa hwa + aux b hub hxb hwb - heq
  exact hyw (by rw [hw, hyx, mul_zero])

/-- An isotropic quadratic form with trivial radical contains two isotropic vectors whose polar
pairing is one. -/
theorem exists_isotropic_pair_of_radical_eq_bot
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) (hiso : ¬Q.Anisotropic) :
    ∃ x y : V, x ≠ 0 ∧ Q x = 0 ∧ Q y = 0 ∧ polar Q x y = 1 := by
  obtain ⟨x, hx, hxQ⟩ := (not_anisotropic_iff_exists Q).mp hiso
  obtain ⟨y, hyQ, hxy⟩ := exists_isotropic_polar_eq_one_of_radical_eq_bot hQ hx hxQ
  exact ⟨x, y, hx, hxQ, hyQ, hxy⟩

/-- For an isotropic quadratic form with trivial radical, every vector `x` outside the kernel of
the polar form, isotropic or not, has an isotropic partner `y` with `polar Q x y = 1`. -/
theorem exists_isotropic_polar_eq_one_of_polarBilin_ne_zero
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) (hiso : ¬Q.Anisotropic) {x : V}
    (hx : Q.polarBilin x ≠ 0) : ∃ y : V, Q y = 0 ∧ polar Q x y = 1 := by
  -- It suffices to find an isotropic vector not orthogonal to `x`, and then to rescale it.
  suffices h : ∃ s, Q s = 0 ∧ polar Q x s ≠ 0 by
    obtain ⟨s, hs, hxs⟩ := h
    exact ⟨(polar Q x s)⁻¹ • s, by simp [QuadraticMap.map_smul, hs],
      by simp [polar_smul_right, hxs]⟩
  by_contra h
  push Not at h
  obtain ⟨e, f, -, he, hf, hef⟩ := exists_isotropic_pair_of_radical_eq_bot hQ hiso
  refine hx (LinearMap.ext fun y => ?_)
  -- Split off the component `z` of `y` orthogonal to the hyperbolic pair `e`, `f`; the vector
  -- `z + e - Q z • f` is isotropic, so `x` is orthogonal to it, to `e` and to `f`, hence to `y`.
  have hz : Q ((y - polar Q f y • e - polar Q e y • f) + e -
      Q (y - polar Q f y • e - polar Q e y • f) • f) = 0 := by
    rw [apply_sub_smul_of_apply_eq_zero hf, QuadraticMap.map_add (⇑Q)]
    simp [he, hf, polar_self, polar_comm Q f e, polar_comm Q y e, polar_comm Q y f, hef]
  have hxz := h _ hz
  simpa [polar_add_right, polar_sub_right, polar_smul_right, h e he, h f hf] using hxz

/-- A quadratic form with trivial radical and a nonzero isotropic vector represents every scalar. -/
theorem represents_of_radical_eq_bot_of_not_anisotropic
    (Q : QuadraticForm K V)
    (hQ : Q.radical = ⊥) (hiso : ¬Q.Anisotropic) (a : K) :
    Represents Q a := by
  obtain ⟨x, y, -, hxQ, -, hxy⟩ := exists_isotropic_pair_of_radical_eq_bot hQ hiso
  exact represents_of_apply_eq_zero_of_isUnit_polar Q hxQ (hxy ▸ isUnit_one) a

/-- A nondegenerate quadratic form with a nonzero isotropic vector represents every scalar. -/
theorem represents_of_nondegenerate_of_not_anisotropic
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hiso : ¬Q.Anisotropic) (a : K) :
    Represents Q a :=
  represents_of_radical_eq_bot_of_not_anisotropic Q hQ.radical_eq_bot hiso a

/-- Over a field, a quadratic form `Q` with trivial radical represents `-c` as soon as, if `Q` is
anisotropic, `c` lies in the square class of some nonzero `c₀` that is the negative of a value
of `Q`. -/
theorem _root_.QuadraticForm.represents_neg_of_forall_anisotropic (Q : QuadraticForm K V)
    (hQ : Q.radical = ⊥) (c : K)
    (h : Q.Anisotropic → ∃ c₀ y, c₀ ≠ 0 ∧ c₀ = -Q y ∧ IsSquare (c / c₀)) :
    Represents Q (-c) := by
  by_cases han : Q.Anisotropic
  · obtain ⟨c₀, y, hc₀, hxy, hsq⟩ := h han
    have hrep : Represents Q (-c₀) :=
      (represents_iff _ _).mpr ⟨y, (neg_eq_iff_eq_neg.mpr hxy).symm⟩
    refine hrep.of_isSquare_div (neg_ne_zero.mpr hc₀) ?_
    simpa [neg_div_neg_eq] using hsq
  · exact represents_of_radical_eq_bot_of_not_anisotropic _ hQ han _

/-- If the orthogonal sum of a form with trivial radical and an anisotropic form on a nonzero
space is isotropic, then some nonzero value of the first form is the negative of a value of the
second (O'Meara, *Introduction to Quadratic Forms*, 66:1). -/
theorem Anisotropic.exists_ne_zero_eq_neg_of_not_anisotropic_prod
    {V' : Type*} [AddCommGroup V'] [Module K V'] [Nontrivial V']
    {U : QuadraticForm K V} {W : QuadraticForm K V'} (hW : W.Anisotropic)
    (hU : U.radical = ⊥) (h : ¬(U.prod W).Anisotropic) :
    ∃ x y, U x ≠ 0 ∧ U x = -W y := by
  -- An anisotropic `U` forces both components of an isotropic vector of the sum to be nonzero;
  -- an isotropic `U` is universal and represents the negative of any nonzero value of `W`.
  by_cases hUiso : U.Anisotropic
  · obtain ⟨⟨x, y⟩, hxy, hzero⟩ := (not_anisotropic_iff_exists _).mp h
    rw [QuadraticMap.prod_apply, add_eq_zero_iff_eq_neg] at hzero
    refine ⟨x, y, fun hx ↦ hxy ?_, hzero⟩
    have hx0 : x = 0 := hUiso x hx
    have hy0 : y = 0 := hW y (by simpa [hx0] using hzero.symm)
    simp [hx0, hy0]
  · obtain ⟨y, hy⟩ := exists_ne (0 : V')
    obtain ⟨x, hx⟩ := represents_of_radical_eq_bot_of_not_anisotropic U hU hUiso (-W y)
    exact ⟨x, y, by simpa [hx] using fun h ↦ hy (hW y h), hx⟩

/-- A unit is represented exactly when adjoining its negative line makes the form isotropic, under
triviality of the quadratic radical.

The added line is the one-dimensional form `x ↦ -a * x²`, written as a scalar multiple of
`QuadraticMap.sq`. -/
theorem mem_unitValueSet_iff_not_anisotropic_prod_of_radical_eq_bot
    (Q : QuadraticForm K V) (hQ : Q.radical = ⊥) (a : Kˣ) :
    a ∈ unitValueSet Q ↔
      ¬(Q.prod ((-(a : K)) • (QuadraticMap.sq : QuadraticForm K K))).Anisotropic := by
  constructor
  · rw [mem_unitValueSet, represents_iff, Set.mem_range]
    rintro ⟨v, hv⟩
    rw [not_anisotropic_iff_exists]
    refine ⟨(v, 1), ?_, ?_⟩
    · simp
    · simp [QuadraticMap.prod_apply, hv]
  · intro h
    rw [mem_unitValueSet, represents_iff, Set.mem_range]
    obtain ⟨⟨v, t⟩, hvt, hzero⟩ := (not_anisotropic_iff_exists _).mp h
    simp only [QuadraticMap.prod_apply, smul_apply, QuadraticMap.sq_apply] at hzero
    by_cases ht : t = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hvt
        simp [hv, ht]
      have hvQ : Q v = 0 := by simpa [ht] using hzero
      obtain ⟨w, hw⟩ := represents_of_radical_eq_bot_of_not_anisotropic Q
        hQ ((not_anisotropic_iff_exists Q).mpr ⟨v, hv, hvQ⟩) (a : K)
      exact ⟨w, hw⟩
    · have hvQ : Q v = (a : K) * (t * t) := by
        simpa [smul_eq_mul] using eq_neg_of_add_eq_zero_left hzero
      refine ⟨t⁻¹ • v, ?_⟩
      rw [Q.map_smul, smul_eq_mul, hvQ]
      field_simp

/-- For a nondegenerate form, a unit is represented exactly when adjoining its negative line
makes the form isotropic. -/
theorem mem_unitValueSet_iff_not_anisotropic_prod
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (a : Kˣ) :
    a ∈ unitValueSet Q ↔
      ¬(Q.prod ((-(a : K)) • (QuadraticMap.sq : QuadraticForm K K))).Anisotropic :=
  mem_unitValueSet_iff_not_anisotropic_prod_of_radical_eq_bot Q hQ.radical_eq_bot a

/-- The orthogonal sum of a form `Q₁` with trivial radical and some unit value and a form `Q₂`
with trivial radical on a nonzero space is isotropic exactly when some unit value `x` of `Q₁` has
`-x` a value of `Q₂`. -/
theorem not_anisotropic_prod_iff_exists_mem_unitValueSet_neg_mem
    {V' : Type*} [AddCommGroup V'] [Module K V'] [Nontrivial V']
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V'} (hQ₁ : Q₁.radical = ⊥)
    (hQ₂ : Q₂.radical = ⊥) (h : (unitValueSet Q₁).Nonempty) :
    ¬(Q₁.prod Q₂).Anisotropic ↔ ∃ x : Kˣ, x ∈ unitValueSet Q₁ ∧ -x ∈ unitValueSet Q₂ := by
  constructor
  · intro hiso
    by_cases hani : Q₂.Anisotropic
    · obtain ⟨x, y, hx, hxy⟩ := hani.exists_ne_zero_eq_neg_of_not_anisotropic_prod hQ₁ hiso
      refine ⟨Units.mk0 _ hx, mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨x, rfl⟩),
        mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨y, ?_⟩)⟩
      rw [Units.val_neg, Units.val_mk0, hxy, neg_neg]
    · -- An isotropic `Q₂` represents every scalar, in particular the negative of a unit value of
      -- `Q₁`.
      obtain ⟨a, ha⟩ := h
      refine ⟨a, ha, ?_⟩
      rw [mem_unitValueSet, Units.val_neg]
      exact represents_of_radical_eq_bot_of_not_anisotropic _ hQ₂ hani _
  · rintro ⟨x, hx₁, hx₂⟩
    exact not_anisotropic_prod_of_represents_neg (mem_unitValueSet.mp hx₁)
      (by simpa using mem_unitValueSet.mp hx₂) x.ne_zero

end QuadraticMap
