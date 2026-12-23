/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.NumberTheory.HeckeRing.Algebra

import TauCeti.NumberTheory.HeckeRing.Normalizer

/-!
# The Hecke ring of a normal subgroup is a group algebra

For a normal subgroup `N` of a group `G` every double coset `N g N` is the coset `g N`, and products
of double cosets are products in `G ⧸ N`. So the Hecke ring of `N` in the whole group `G`, with
coefficients in a commutative semiring `R`, is the group algebra `R[G ⧸ N]`. It is commutative when
`G ⧸ N` is, in particular when `G` is commutative.

When `N` is the kernel of a surjection `v : G → ℤ`, the group algebra is the Laurent polynomial
algebra: the double coset of `g` corresponds to `T ^ v(g)`. The example to keep in mind is
`ℤ_qˣ ⊂ ℚ_qˣ` with the `q`-adic valuation.

## Main definitions

* `HeckeCoset.quotientEquiv`: the double cosets of `N` in `G` are the elements of `G ⧸ N`.
* `HeckeCosetModule.quotientAlgEquiv`: the Hecke ring of `N` in `G` is the group algebra of `G ⧸ N`.
* `HeckeCosetModule.laurentAlgEquiv`: the Hecke ring of the kernel of a surjection `G → ℤ` is the
  Laurent polynomial algebra.
* `HeckeCosetModule.algEquivOfSubsingleton`: the Hecke ring of a trivial group is `R`.

## Main results

* `IsHeckeTriple.top_of_normal`: a normal subgroup is commensurated by the whole group.
* `HeckeCosetModule.mul_comm_of_normal`: the Hecke ring of `N` in `G` is commutative when `G ⧸ N`
  is.
* `HeckeCosetModule.mul_comm_of_commGroup`: the Hecke ring of a subgroup of a commutative group is
  commutative.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule LaurentPolynomial

variable {G : Type*} [Group G] {N : Subgroup G}

/-- **A normal subgroup and the whole group form a Hecke pair.** -/
instance IsHeckeTriple.top_of_normal [N.Normal] : IsHeckeTriple (⊤ : Submonoid G) N N where
  left_le := le_top
  right_le := le_top
  commensurable := .refl N
  le_commensurator_right g _ := by
    rw [mem_toSubmonoid, Commensurable.commensurator_mem_iff, Normal.conj_smul_eq_self]

namespace HeckeCoset

/-- **The double cosets of a normal subgroup are its cosets**: `N g N` corresponds to `g N`. -/
def quotientEquiv (N : Subgroup G) [N.Normal] : HeckeCoset (⊤ : Submonoid G) N N ≃ G ⧸ N where
  toFun := Quotient.lift (fun g : (⊤ : Submonoid G) ↦ ((g : G) : G ⧸ N)) fun a b hab ↦ by
    obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
    rw [h, QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff x).mpr hx,
      (QuotientGroup.eq_one_iff y).mpr hy, one_mul, mul_one]
  invFun := Quotient.lift (fun g : G ↦ mk N N ⟨g, Submonoid.mem_top g⟩) fun a b hab ↦
    (mk_eq_mk_of_mem (mem_doubleCoset.mpr
      ⟨1, one_mem N, a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp⟩)).symm
  left_inv D := Quotient.inductionOn D fun _ ↦ rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ rfl

variable [N.Normal]

/-- `quotientEquiv` sends the double coset of `g` to the class of `g`. -/
@[simp]
theorem quotientEquiv_mk (g : (⊤ : Submonoid G)) : quotientEquiv N (mk N N g) = (g : G) :=
  (rfl)

/-- The inverse of `quotientEquiv` sends the class of `g` to the double coset of `g`. -/
@[simp]
theorem quotientEquiv_symm_mk (g : G) :
    (quotientEquiv N).symm (g : G ⧸ N) = mk N N ⟨g, Submonoid.mem_top g⟩ :=
  (rfl)

end HeckeCoset

namespace HeckeCosetModule

variable (R : Type*) [CommSemiring R]

section Normal

variable (N) [N.Normal]

/-- The Hecke ring of a normal subgroup and the group algebra of the quotient, as modules. -/
private noncomputable def quotientLinearEquiv :
    𝕋 (⊤ : Submonoid G) N R ≃ₗ[R] MonoidAlgebra R (G ⧸ N) :=
  (Finsupp.domLCongr (HeckeCoset.quotientEquiv N)).trans (MonoidAlgebra.coeffLinearEquiv R).symm

private theorem quotientLinearEquiv_single_mk (g : (⊤ : Submonoid G)) (a : R) :
    quotientLinearEquiv N R (single R (HeckeCoset.mk N N g) a) =
      MonoidAlgebra.single ((g : G) : G ⧸ N) a := by
  -- `HeckeCosetModule` is a type synonym of `Finsupp`: compute at that type
  have h (v : HeckeCoset (⊤ : Submonoid G) N N →₀ R) (x : G ⧸ N) :
      (quotientLinearEquiv N R v).coeff x = v ((HeckeCoset.quotientEquiv N).symm x) := rfl
  classical
  ext x
  refine (h _ x).trans ((single_apply (R := R)).trans ?_)
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr ((HeckeCoset.quotientEquiv N).eq_symm_apply.trans eq_comm) rfl rfl

private theorem quotientLinearEquiv_mul (f g : 𝕋 (⊤ : Submonoid G) N R) :
    quotientLinearEquiv N R (f * g) = quotientLinearEquiv N R f * quotientLinearEquiv N R g := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.zero_mul, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.add_mul, map_add, ih₁, ih₂]
  | hsingle D a =>
  induction g using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.mul_zero, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.mul_add, map_add, ih₁, ih₂]
  | hsingle E b =>
  induction D using HeckeCoset.induction with | h x =>
  induction E using HeckeCoset.induction with | h y =>
  rw [← smul_single_one R (HeckeCoset.mk N N x) a, ← smul_single_one R (HeckeCoset.mk N N y) b,
    smul_mul_smul_comm,
    single_mul_single_of_mem_normalizer R (N.normalizer_eq_top.ge (mem_top _)),
    smul_single_one, smul_single_one, smul_single_one, quotientLinearEquiv_single_mk,
    quotientLinearEquiv_single_mk, quotientLinearEquiv_single_mk, MonoidAlgebra.single_mul_single]
  rfl

/-- **The Hecke ring of a normal subgroup `N` in the whole group `G` is the group algebra of
`G ⧸ N`**, the double coset `N g N` corresponding to the class of `g`. -/
noncomputable def quotientAlgEquiv :
    𝕋 (⊤ : Submonoid G) N R ≃ₐ[R] MonoidAlgebra R (G ⧸ N) :=
  AlgEquiv.ofLinearEquiv (quotientLinearEquiv N R) (quotientLinearEquiv_mul N R)

/-- `quotientAlgEquiv` sends the double coset of `g` to the class of `g`. -/
@[simp]
theorem quotientAlgEquiv_single_mk (g : (⊤ : Submonoid G)) (a : R) :
    quotientAlgEquiv N R (single R (HeckeCoset.mk N N g) a) =
      MonoidAlgebra.single ((g : G) : G ⧸ N) a :=
  quotientLinearEquiv_single_mk N R g a

/-- **The Hecke ring of a normal subgroup `N` in the whole group `G` is commutative when `G ⧸ N`
is**, in particular when `G` is commutative. -/
theorem mul_comm_of_normal [IsMulCommutative (G ⧸ N)] (f g : 𝕋 (⊤ : Submonoid G) N R) :
    f * g = g * f := by
  let : CommGroup (G ⧸ N) :=
    { QuotientGroup.Quotient.group N with mul_comm := IsMulCommutative.is_comm.comm }
  refine (quotientAlgEquiv N R).injective ?_
  rw [map_mul, map_mul]
  exact _root_.mul_comm (G := MonoidAlgebra R (G ⧸ N)) _ _

/-- **The Hecke ring of a subgroup `N` in a commutative group `G` is commutative.** -/
theorem mul_comm_of_commGroup {G : Type*} [CommGroup G] (N : Subgroup G)
    (f g : 𝕋 (⊤ : Submonoid G) N R) : f * g = g * f :=
  have : IsMulCommutative (G ⧸ N) := ⟨⟨_root_.mul_comm⟩⟩
  mul_comm_of_normal N R f g

/-- **The Hecke ring of a trivial group is the coefficient semiring.** -/
noncomputable def algEquivOfSubsingleton [Subsingleton G] : 𝕋 (⊤ : Submonoid G) N R ≃ₐ[R] R :=
  have : Subsingleton (G ⧸ N) := Quotient.instSubsingletonQuotient _
  (quotientAlgEquiv N R).trans (MonoidAlgebra.uniqueAlgEquiv R (G ⧸ N))

/-- `algEquivOfSubsingleton` sends a multiple of the only double coset to its coefficient. -/
@[simp]
theorem algEquivOfSubsingleton_single [Subsingleton G]
    (D : HeckeCoset (⊤ : Submonoid G) N N) (a : R) :
    algEquivOfSubsingleton N R (single R D a) = a := by
  have : Subsingleton (G ⧸ N) := Quotient.instSubsingletonQuotient _
  induction D using HeckeCoset.induction with | h g =>
  rw [algEquivOfSubsingleton, AlgEquiv.trans_apply, quotientAlgEquiv_single_mk,
    ← AlgEquiv.eq_symm_apply, MonoidAlgebra.uniqueAlgEquiv_symm_apply]
  exact congrArg (MonoidAlgebra.single · a) (Subsingleton.elim _ _)

end Normal

section Laurent

variable [IsHeckeTriple (⊤ : Submonoid G) N N] {v : G →* Multiplicative ℤ}

/-- **The Hecke ring of the kernel of a surjection `v : G → ℤ` is the Laurent polynomial algebra**,
the double coset of `g` corresponding to `T ^ v(g)`. -/
noncomputable def laurentAlgEquiv (hv : Function.Surjective v) (hN : v.ker = N) :
    𝕋 (⊤ : Submonoid G) N R ≃ₐ[R] R[T;T⁻¹] :=
  have : N.Normal := hN ▸ inferInstance
  (quotientAlgEquiv N R).trans <|
    (MonoidAlgebra.domCongr R R ((QuotientGroup.quotientMulEquivOfEq hN.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective v hv))).trans
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R ℤ).symm

/-- `laurentAlgEquiv` sends the double coset of `g` to `T ^ v(g)`. -/
@[simp]
theorem laurentAlgEquiv_single_mk (hv : Function.Surjective v) (hN : v.ker = N)
    (g : (⊤ : Submonoid G)) (a : R) :
    laurentAlgEquiv R hv hN (single R (HeckeCoset.mk N N g) a) =
      LaurentPolynomial.C a * LaurentPolynomial.T (v g).toAdd := by
  have : N.Normal := hN ▸ inferInstance
  rw [laurentAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply, quotientAlgEquiv_single_mk,
    AlgEquiv.symm_apply_eq, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, MonoidAlgebra.domCongr_single]
  rfl

end Laurent

end HeckeCosetModule
