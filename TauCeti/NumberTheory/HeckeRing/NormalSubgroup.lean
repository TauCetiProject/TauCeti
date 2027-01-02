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
public import TauCeti.NumberTheory.HeckeRing.Commensurated

import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Basic
import TauCeti.NumberTheory.HeckeRing.Normalizer

/-!
# The Hecke ring of a normal subgroup is a group algebra

For a normal subgroup `N` of a group `G` every double coset `N g N` is the coset `g N`, and products
of double cosets are products in `G ⧸ N`. So the Hecke ring of `N` in the whole group `G`, with
coefficients in a commutative semiring `R`, is the group algebra `R[G ⧸ N]`, and the Hecke ring of
`N` in a submonoid `Δ` is the monoid algebra of the image of `Δ` in `G ⧸ N`. These rings are
commutative when `G ⧸ N` is, in particular when `G` is commutative.

When `N` is the kernel of a surjection `v : G → ℤ`, the group algebra is the Laurent polynomial
algebra: the double coset of `g` corresponds to `T ^ v(g)`. The example to keep in mind is
`ℤ_qˣ ⊂ ℚ_qˣ` with the `q`-adic valuation.

## Main definitions

* `HeckeCoset.quotientEquiv`: the double cosets of `N` in `G` are the elements of `G ⧸ N`.
* `HeckeCosetModule.quotientAlgEquiv`: the Hecke ring of `N` in `G` is the group algebra of `G ⧸ N`.
* `HeckeCosetModule.quotientMapAlgEquiv`: the Hecke ring of `N` in a submonoid `Δ` is the monoid
  algebra of the image of `Δ` in `G ⧸ N`.
* `HeckeCosetModule.laurentAlgEquiv`: the Hecke ring of the kernel of a surjection `G → ℤ` is the
  Laurent polynomial algebra.
* `HeckeCosetModule.algEquivOfSubsingleton`: the Hecke ring of `N` in `G` is `R` when `G ⧸ N` is
  trivial.

## Main results

* `HeckeCosetModule.mul_comm_of_isMulCommutative_quotient`: the Hecke ring of `N` in a
  submonoid of `G` is commutative when `G ⧸ N` is.
* `HeckeCosetModule.mul_comm_of_commGroup`: the Hecke ring of a subgroup of a commutative group is
  commutative.
* `HeckeCosetModule.coeff_quotientMapAlgEquiv_apply`,
  `HeckeCosetModule.coeff_quotientAlgEquiv_apply`, `HeckeCosetModule.coeff_laurentAlgEquiv_apply`:
  the coefficients of the presentations are the values of functions on `G`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule LaurentPolynomial

variable {G : Type*} [Group G] {N : Subgroup G}

namespace HeckeCoset

/-- **The double cosets of a normal subgroup are its cosets**: `N g N` corresponds to `g N`. -/
def quotientEquiv (N : Subgroup G) [N.Normal] : HeckeCoset (⊤ : Submonoid G) N N ≃ G ⧸ N where
  toFun := Quotient.lift (fun g : (⊤ : Submonoid G) ↦ ((g : G) : G ⧸ N)) fun a b hab ↦ by
    obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
    simp [h, (QuotientGroup.eq_one_iff x).mpr hx, (QuotientGroup.eq_one_iff y).mpr hy]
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

/-- **The double cosets of a normal subgroup `N` in a submonoid `Δ`** are the elements of the image
of `Δ` in `G ⧸ N`. -/
noncomputable def quotientMapEquiv (N : Subgroup G) [N.Normal] (Δ : Submonoid G) :
    HeckeCoset Δ N N ≃ Δ.map (QuotientGroup.mk' N) :=
  Equiv.ofBijective (fun D ↦ ⟨quotientEquiv N (D.map le_top le_rfl le_rfl), by
    induction D using HeckeCoset.induction with | h g =>
    simpa using Submonoid.mem_map_of_mem (QuotientGroup.mk' N) g.property⟩)
    ⟨fun _ _ h ↦ map_injective_of_le le_top ((quotientEquiv N).injective (congrArg Subtype.val h)),
      fun ⟨_, g, hg, h⟩ ↦ ⟨mk N N ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩⟩

/-- `quotientMapEquiv` sends the double coset of `g` to the class of `g`. -/
@[simp]
theorem quotientMapEquiv_mk {Δ : Submonoid G} (g : Δ) :
    quotientMapEquiv N Δ (mk N N g) =
      ⟨((g : G) : G ⧸ N), Submonoid.mem_map_of_mem _ g.property⟩ :=
  -- the first component of `quotientMapEquiv N Δ D` is `quotientEquiv N (D.map _ _ _)`
  Subtype.ext ((congrArg (quotientEquiv N) (map_mk le_top le_rfl le_rfl g)).trans
    (quotientEquiv_mk _))

/-- The inverse of `quotientMapEquiv` sends the class of `g` to the double coset of `g`. -/
@[simp]
theorem quotientMapEquiv_symm_mk {Δ : Submonoid G} (g : Δ) :
    (quotientMapEquiv N Δ).symm ⟨((g : G) : G ⧸ N), Submonoid.mem_map_of_mem _ g.property⟩ =
      mk N N g :=
  (Equiv.symm_apply_eq _).2 (quotientMapEquiv_mk g).symm

end HeckeCoset

namespace HeckeCosetModule

variable (R : Type*) [CommSemiring R]

section Normal

variable (N) [N.Normal]

/-- The Hecke ring of a normal subgroup `N` in a submonoid `Δ` and the monoid algebra of the image
of `Δ` in the quotient by `N`, as modules. -/
private noncomputable def quotientMapLinearEquiv (Δ : Submonoid G) :
    𝕋 Δ N R ≃ₗ[R] MonoidAlgebra R (Δ.map (QuotientGroup.mk' N)) :=
  (Finsupp.domLCongr (HeckeCoset.quotientMapEquiv N Δ)).trans
    (MonoidAlgebra.coeffLinearEquiv R).symm

private theorem quotientMapLinearEquiv_single_mk {Δ : Submonoid G} (g : Δ) (a : R) :
    quotientMapLinearEquiv N R Δ (single R (HeckeCoset.mk N N g) a) =
      MonoidAlgebra.single ⟨((g : G) : G ⧸ N), Submonoid.mem_map_of_mem _ g.property⟩ a := by
  rw [← HeckeCoset.quotientMapEquiv_mk, ← MonoidAlgebra.ofCoeff_single, single_eq_finsuppSingle]
  -- By definition the equivalence is `MonoidAlgebra.ofCoeff` after `Finsupp.domLCongr`. This cannot
  -- be rewritten, since its domain is `HeckeCosetModule`, a type synonym of `Finsupp`.
  exact congrArg MonoidAlgebra.ofCoeff (Finsupp.domLCongr_single _ _ a)

private theorem quotientMapLinearEquiv_mul {Δ : Submonoid G} [IsHeckeTriple Δ N N]
    (f g : 𝕋 Δ N R) : quotientMapLinearEquiv N R Δ (f * g) =
      quotientMapLinearEquiv N R Δ f * quotientMapLinearEquiv N R Δ g := by
  refine LinearMap.map_mul_of_basis (quotientMapLinearEquiv N R Δ).toLinearMap (fun D E ↦ ?_) f g
  induction D using HeckeCoset.induction with | h x =>
  induction E using HeckeCoset.induction with | h y =>
  simp only [single_mul_single_of_mem_normalizer R (N.normalizer_eq_top.ge (mem_top _)),
    LinearEquiv.coe_toLinearMap, quotientMapLinearEquiv_single_mk, MonoidAlgebra.single_mul_single,
    _root_.mul_one]
  exact congrArg (MonoidAlgebra.single · 1) (Subtype.ext (QuotientGroup.mk_mul N (x : G) y))

/-- **The Hecke ring of a normal subgroup `N` of `G` in a submonoid `Δ` is the monoid algebra of the
image of `Δ` in `G ⧸ N`**, the double coset `N g N` corresponding to the class of `g`. For `Δ = G`
see `HeckeCosetModule.quotientAlgEquiv`. -/
noncomputable def quotientMapAlgEquiv (Δ : Submonoid G) [IsHeckeTriple Δ N N] :
    𝕋 Δ N R ≃ₐ[R] MonoidAlgebra R (Δ.map (QuotientGroup.mk' N)) :=
  AlgEquiv.ofLinearEquiv (quotientMapLinearEquiv N R Δ) (quotientMapLinearEquiv_mul N R)

/-- `quotientMapAlgEquiv` sends the double coset of `g` to the class of `g`. -/
@[simp]
theorem quotientMapAlgEquiv_single_mk {Δ : Submonoid G} [IsHeckeTriple Δ N N] (g : Δ) (a : R) :
    quotientMapAlgEquiv N R Δ (single R (HeckeCoset.mk N N g) a) =
      MonoidAlgebra.single ⟨((g : G) : G ⧸ N), Submonoid.mem_map_of_mem _ g.property⟩ a :=
  quotientMapLinearEquiv_single_mk N R g a

/-- The inverse of `quotientMapAlgEquiv` sends the class of `g` to the double coset of `g`. -/
@[simp]
theorem quotientMapAlgEquiv_symm_single_mk {Δ : Submonoid G} [IsHeckeTriple Δ N N] (g : Δ) (a : R) :
    (quotientMapAlgEquiv N R Δ).symm (MonoidAlgebra.single
      ⟨((g : G) : G ⧸ N), Submonoid.mem_map_of_mem _ g.property⟩ a) =
        single R (HeckeCoset.mk N N g) a :=
  (AlgEquiv.symm_apply_eq _).2 (quotientMapAlgEquiv_single_mk N R g a).symm

/-- The coefficient of `x` in the image of `f` under `quotientMapAlgEquiv` is the coefficient in `f`
of the double coset corresponding to `x`. -/
@[simp]
theorem coeff_quotientMapAlgEquiv_apply {Δ : Submonoid G} [IsHeckeTriple Δ N N] (f : 𝕋 Δ N R)
    (x : Δ.map (QuotientGroup.mk' N)) :
    (quotientMapAlgEquiv N R Δ f).coeff x = f ((HeckeCoset.quotientMapEquiv N Δ).symm x) :=
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, on which the equivalence is `domLCongr`
  Finsupp.equivMapDomain_apply (HeckeCoset.quotientMapEquiv N Δ) f x

/-- **The Hecke ring of a normal subgroup `N` in the whole group `G` is the group algebra of
`G ⧸ N`**, the double coset `N g N` corresponding to the class of `g`. -/
noncomputable def quotientAlgEquiv :
    𝕋 (⊤ : Submonoid G) N R ≃ₐ[R] MonoidAlgebra R (G ⧸ N) :=
  (quotientMapAlgEquiv N R ⊤).trans <| MonoidAlgebra.domCongr R R <|
    (MulEquiv.submonoidCongr ((MonoidHom.mrange_eq_map _).symm.trans
      (MonoidHom.mrange_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N)))).trans
        Submonoid.topEquiv

/-- `quotientAlgEquiv` sends the double coset of `g` to the class of `g`. -/
@[simp]
theorem quotientAlgEquiv_single_mk (g : (⊤ : Submonoid G)) (a : R) :
    quotientAlgEquiv N R (single R (HeckeCoset.mk N N g) a) =
      MonoidAlgebra.single ((g : G) : G ⧸ N) a := by
  rw [quotientAlgEquiv, AlgEquiv.trans_apply, quotientMapAlgEquiv_single_mk,
    MonoidAlgebra.domCongr_single]
  -- the isomorphism from the image of `⊤` to `G ⧸ N` forgets the membership proof
  rfl

/-- The inverse of `quotientAlgEquiv` sends the class of `g` to the double coset of `g`. -/
@[simp]
theorem quotientAlgEquiv_symm_single_mk (g : G) (a : R) :
    (quotientAlgEquiv N R).symm (MonoidAlgebra.single (g : G ⧸ N) a) =
      single R (HeckeCoset.mk N N ⟨g, Submonoid.mem_top g⟩) a :=
  (AlgEquiv.symm_apply_eq _).2 (quotientAlgEquiv_single_mk N R ⟨g, Submonoid.mem_top g⟩ a).symm

/-- The coefficient of `x` in the image of `f` under `quotientAlgEquiv` is the coefficient in `f` of
the double coset corresponding to `x`. -/
@[simp]
theorem coeff_quotientAlgEquiv_apply (f : 𝕋 (⊤ : Submonoid G) N R) (x : G ⧸ N) :
    (quotientAlgEquiv N R f).coeff x = f ((HeckeCoset.quotientEquiv N).symm x) := by
  rw [quotientAlgEquiv, AlgEquiv.trans_apply, MonoidAlgebra.coeff_domCongr,
    coeff_quotientMapAlgEquiv_apply]
  induction x using QuotientGroup.induction_on with | H g =>
  -- the isomorphism from `G ⧸ N` to the image of `⊤` only adds the membership proof
  exact congrArg f ((HeckeCoset.quotientMapEquiv_symm_mk ⟨g, Submonoid.mem_top g⟩).trans
    (HeckeCoset.quotientEquiv_symm_mk g).symm)

open scoped IsMulCommutative in
/-- **The Hecke ring of a normal subgroup `N` of `G` is commutative when `G ⧸ N` is**, for every
submonoid `Δ` of `G` that contains `N`. -/
theorem mul_comm_of_isMulCommutative_quotient [IsMulCommutative (G ⧸ N)] {Δ : Submonoid G}
    [IsHeckeTriple Δ N N] (f g : 𝕋 Δ N R) : f * g = g * f := by
  refine mapSubmonoidRingHom_injective R (le_top (a := Δ)) ((quotientAlgEquiv N R).injective ?_)
  simp only [map_mul]
  exact _root_.mul_comm (G := MonoidAlgebra R (G ⧸ N)) _ _

/-- **The Hecke ring of a subgroup `N` of a commutative group `G` is commutative**, for every
submonoid `Δ` of `G` that contains `N`. -/
theorem mul_comm_of_commGroup {G : Type*} [CommGroup G] (N : Subgroup G) {Δ : Submonoid G}
    [IsHeckeTriple Δ N N] (f g : 𝕋 Δ N R) : f * g = g * f :=
  have : IsMulCommutative (G ⧸ N) := ⟨⟨_root_.mul_comm⟩⟩
  mul_comm_of_isMulCommutative_quotient N R f g

/-- **The Hecke ring of a normal subgroup `N` in `G` is the coefficient semiring when `G ⧸ N` is
trivial**, that is, when `N = ⊤`; in particular when `G` is trivial. -/
noncomputable def algEquivOfSubsingleton [Subsingleton (G ⧸ N)] :
    𝕋 (⊤ : Submonoid G) N R ≃ₐ[R] R :=
  (quotientAlgEquiv N R).trans (MonoidAlgebra.uniqueAlgEquiv R (G ⧸ N))

/-- `algEquivOfSubsingleton` sends a multiple of the only double coset to its coefficient. -/
@[simp]
theorem algEquivOfSubsingleton_single [Subsingleton (G ⧸ N)]
    (D : HeckeCoset (⊤ : Submonoid G) N N) (a : R) :
    algEquivOfSubsingleton N R (single R D a) = a := by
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
  (quotientAlgEquiv N R).trans
    (TauCeti.monoidAlgebraAlgEquivLaurentPolynomial R R (QuotientGroup.liftEquiv N hv hN.symm))

/-- `laurentAlgEquiv` sends the double coset of `g` to `T ^ v(g)`. -/
@[simp]
theorem laurentAlgEquiv_single_mk (hv : Function.Surjective v) (hN : v.ker = N)
    (g : (⊤ : Submonoid G)) (a : R) :
    laurentAlgEquiv R hv hN (single R (HeckeCoset.mk N N g) a) =
      LaurentPolynomial.C a * LaurentPolynomial.T (v g).toAdd := by
  have : N.Normal := hN ▸ inferInstance
  rw [laurentAlgEquiv, AlgEquiv.trans_apply, quotientAlgEquiv_single_mk,
    TauCeti.monoidAlgebraAlgEquivLaurentPolynomial_single, QuotientGroup.liftEquiv_coe]

/-- The coefficient of `T ^ v(g)` in the image of `f` under `laurentAlgEquiv` is the value of `f` at
the double coset of `g`. -/
@[simp]
theorem coeff_laurentAlgEquiv_apply (hv : Function.Surjective v) (hN : v.ker = N)
    (f : 𝕋 (⊤ : Submonoid G) N R) (g : G) :
    (laurentAlgEquiv R hv hN f).coeff (v g).toAdd =
      f (HeckeCoset.mk N N ⟨g, Submonoid.mem_top g⟩) := by
  have : N.Normal := hN ▸ inferInstance
  have h : (QuotientGroup.liftEquiv N hv hN.symm).symm (v g) = (g : G ⧸ N) := by
    simp [MulEquiv.symm_apply_eq]
  simp [laurentAlgEquiv, h]

end Laurent

end HeckeCosetModule
