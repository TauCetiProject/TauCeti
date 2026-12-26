/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Congr

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Pi
import TauCeti.GroupTheory.Index.Pi
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Product

/-!
# The Hecke ring of a finite product of Hecke pairs

Let `(Δ i, H i)`, for `i` in a finite type, be Hecke pairs in groups `G i`. Then `(∏ Δ i, ∏ H i)`
is a Hecke pair in `∀ i, G i`, its double cosets are the tuples of double cosets of the factors, and
its Hecke ring is the tensor product of the Hecke rings of the factors, `⨂ [H i g_i H i]`
corresponding to the double coset of `g`. In particular it is commutative when the Hecke rings of
the factors are.

Finiteness of the index type is essential: in an infinite product, `∏ H i` and `g (∏ H i) g⁻¹` are
in general not commensurable, since infinitely many indices `[H i : H i ∩ g_i (H i) g_i⁻¹] > 1`
multiply to an infinite index.

This describes the Hecke ring of the group of points of a reductive group at finitely many places,
relative to a product of local levels. For two factors, possibly of different kinds, see
`TauCeti/NumberTheory/HeckeRing/Product/Prod.lean`.

## Main definitions

* `HeckeCoset.piEquiv`: the double cosets of a product are the tuples of double cosets.
* `HeckeCosetModule.piTensorLinearEquiv`: the Hecke coset module of a finite product is the tensor
  product of those of the factors.
* `HeckeCosetModule.piTensorAlgEquiv`: the Hecke ring of a finite product is the tensor product of
  the Hecke rings of the factors, as an algebra.
* `HeckeCosetModule.piTensorTopAlgEquiv`: the same when every `Δ i` is the whole group.

## Main results

* `IsHeckeTriple.pi`, `IsHeckeTriple.top_pi`: a finite product of Hecke triples is a Hecke triple.
* `HeckeCoset.degree_piEquiv`: degrees multiply.
* `HeckeCosetModule.mul_comm_pi`, `HeckeCosetModule.mul_comm_top_pi`: the Hecke ring of a finite
  product is commutative when those of the factors are.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule Pointwise TensorProduct

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {Δ : ∀ i, Submonoid (G i)}
  {H₁ H₂ H : ∀ i, Subgroup (G i)}

namespace IsHeckeTriple

/-- **A finite product of Hecke triples is a Hecke triple.** -/
instance pi [Finite ι] [∀ i, IsHeckeTriple (Δ i) (H₁ i) (H₂ i)] :
    IsHeckeTriple (Submonoid.pi Set.univ Δ) (Subgroup.pi Set.univ H₁)
      (Subgroup.pi Set.univ H₂) where
  left_le _ hx i hi := mem_of_mem_left (H₂ i) (hx i hi)
  right_le _ hx i hi := mem_of_mem_right (H₁ i) (hx i hi)
  commensurable := Commensurable.pi_iff.mpr fun i ↦ commensurable (Δ := Δ i)
  le_commensurator_right x hx := by
    rw [mem_toSubmonoid, Commensurable.commensurator_pi]
    exact fun i hi ↦ le_commensurator_right (H₁ i) (hx i hi)

/-- **A finite product of Hecke triples of whole groups** is a Hecke triple of the whole product
group: if `G i` commensurates `H₁ i` and `H₂ i` for every `i`, then `∀ i, G i` commensurates
`∏ H₁ i` and `∏ H₂ i`. -/
instance top_pi [Finite ι] [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (H₁ i) (H₂ i)] :
    IsHeckeTriple (⊤ : Submonoid (∀ i, G i)) (Subgroup.pi Set.univ H₁)
      (Subgroup.pi Set.univ H₂) :=
  Submonoid.pi_top (M := G) Set.univ ▸ pi

end IsHeckeTriple

namespace HeckeCoset

/-- **The double cosets of a product are the tuples of double cosets**: the tuple of the double
cosets `H₁ i g_i H₂ i` corresponds to the double coset of `g`. The index type may be infinite. -/
noncomputable def piEquiv :
    (∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) ≃
      HeckeCoset (Submonoid.pi Set.univ Δ) (Subgroup.pi Set.univ H₁)
        (Subgroup.pi Set.univ H₂) where
  toFun D := mk _ _ ⟨fun i ↦ (D i).rep, fun i _ ↦ (D i).rep.property⟩
  invFun D i := Quotient.map
    (fun g : Submonoid.pi Set.univ Δ ↦ (⟨g.val i, g.property i (Set.mem_univ i)⟩ : Δ i))
    (fun a b hab ↦ by
      obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨x i, hx i (Set.mem_univ i), y i, hy i (Set.mem_univ i), congrFun h i⟩) D
  left_inv D := funext fun i ↦ mk_rep (D i)
  right_inv D := by
    induction D using HeckeCoset.induction with
    | h g =>
      have hset := (congrArg₂ (doubleCoset (g : ∀ i, G i)) (coe_pi Set.univ H₁)
        (coe_pi Set.univ H₂)).trans (doubleCoset_pi _ _ _)
      exact mk_eq_mk_of_mem <| hset ▸ fun i _ ↦
        rep_mk_mem_doubleCoset (⟨g.val i, g.property i (Set.mem_univ i)⟩ : Δ i)

/-- The inverse of `piEquiv` sends the double coset of `g` to the double cosets of the coordinates
of `g`. -/
@[simp]
theorem piEquiv_symm_mk (g : Submonoid.pi Set.univ Δ) :
    piEquiv.symm (mk (Subgroup.pi Set.univ H₁) (Subgroup.pi Set.univ H₂) g) =
      fun i ↦ mk (H₁ i) (H₂ i) ⟨g.val i, g.property i (Set.mem_univ i)⟩ :=
  (rfl)

/-- `piEquiv` sends the double cosets of the `g i` to the double coset of `g`. -/
@[simp]
theorem piEquiv_mk (g : ∀ i, Δ i) :
    piEquiv (fun i ↦ mk (H₁ i) (H₂ i) (g i)) =
      mk (Subgroup.pi Set.univ H₁) (Subgroup.pi Set.univ H₂)
        ⟨fun i ↦ g i, fun i _ ↦ (g i).property⟩ := by
  rw [← Equiv.eq_symm_apply, piEquiv_symm_mk]

/-- `piEquiv` sends the tuple of identity double cosets to the identity double coset. -/
@[simp]
theorem piEquiv_one : piEquiv (1 : ∀ i, HeckeCoset (Δ i) (H i) (H i)) = 1 := by
  have h : (1 : ∀ i, HeckeCoset (Δ i) (H i) (H i)) =
      fun i ↦ mk (H i) (H i) ⟨1, (Δ i).one_mem⟩ := funext fun _ ↦ HeckeCoset.one_def _
  rw [h, piEquiv_mk, HeckeCoset.one_def]
  exact mk_congr_val (funext fun _ ↦ (Pi.one_apply _).symm)

/-- **The underlying set of `piEquiv D`** is the product of those of the `D i`. -/
@[simp]
theorem toSet_piEquiv (D : ∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) :
    (piEquiv D).toSet = Set.pi Set.univ fun i ↦ (D i).toSet := by
  have hD : D = fun i ↦ mk (H₁ i) (H₂ i) (D i).rep := funext fun i ↦ (mk_rep (D i)).symm
  rw [hD, piEquiv_mk, toSet_mk, coe_pi, coe_pi, doubleCoset_pi]
  simp only [toSet_mk]

/-- The chosen representative of `piEquiv D` lies in the double coset of the tuple of chosen
representatives of the `D i`. -/
theorem rep_piEquiv_mem_doubleCoset (D : ∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) :
    ((piEquiv D).rep : ∀ i, G i) ∈
      doubleCoset (fun i ↦ ((D i).rep : G i)) (Subgroup.pi Set.univ H₁ : Set (∀ i, G i))
        (Subgroup.pi Set.univ H₂) := by
  have h := rep_mem (piEquiv D)
  rw [toSet_piEquiv] at h
  simpa only [coe_pi, doubleCoset_pi, toSet_eq_doubleCoset_rep] using h

/-- **Degrees multiply**: `∏ H₁ i g_i H₂ i` contains `∏ deg(H₁ i g_i H₂ i)` left cosets of
`∏ H₂ i`. -/
@[simp]
theorem degree_piEquiv [Fintype ι] (D : ∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) :
    (piEquiv D).degree = ∏ i, (D i).degree := by
  have hD : D = fun i ↦ mk (H₁ i) (H₂ i) (D i).rep := funext fun i ↦ (mk_rep (D i)).symm
  rw [hD, piEquiv_mk]
  simp only [degree_mk, toConjAct_smul_eq_mulAut_conj_smul, conj_smul_pi,
    TauCeti.subgroup_relIndex_pi_univ]

end HeckeCoset

namespace HeckeCosetModule

section Tensor

variable [Fintype ι] (R : Type*) [CommSemiring R]

/-- **The Hecke coset module of a finite product is the tensor product of those of the factors**,
the tensor `⨂ [D i]` corresponding to the double coset `HeckeCoset.piEquiv D`. -/
noncomputable def piTensorLinearEquiv :
    (⨂[R] i, HeckeCosetModule (Δ i) (H₁ i) (H₂ i) R) ≃ₗ[R]
      HeckeCosetModule (Submonoid.pi Set.univ Δ) (Subgroup.pi Set.univ H₁)
        (Subgroup.pi Set.univ H₂) R := by
  classical
  exact (PiTensorProduct.ofFinsuppEquiv'
    (κ := fun i ↦ HeckeCoset (Δ i) (H₁ i) (H₂ i))).trans (Finsupp.domLCongr HeckeCoset.piEquiv)

/-- The coefficients of the image of a pure tensor `⨂ f i` are the products of the coefficients of
the `f i`. -/
@[simp]
theorem piTensorLinearEquiv_tprod_apply (f : ∀ i, HeckeCosetModule (Δ i) (H₁ i) (H₂ i) R)
    (D : ∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) :
    piTensorLinearEquiv R (⨂ₜ[R] i, f i) (HeckeCoset.piEquiv D) = ∏ i, f i (D i) := by
  classical
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, whose evaluation lemmas apply here
  exact (congrArg (PiTensorProduct.ofFinsuppEquiv'
    (κ := fun i ↦ HeckeCoset (Δ i) (H₁ i) (H₂ i)) (⨂ₜ[R] i, f i))
      (HeckeCoset.piEquiv.symm_apply_apply D)).trans
        (PiTensorProduct.ofFinsuppEquiv'_apply_apply
          (κ := fun i ↦ HeckeCoset (Δ i) (H₁ i) (H₂ i)) f D)

/-- The image of a tensor of basis elements is a basis element. -/
@[simp]
theorem piTensorLinearEquiv_tprod_single (D : ∀ i, HeckeCoset (Δ i) (H₁ i) (H₂ i)) (a : ι → R) :
    piTensorLinearEquiv R (⨂ₜ[R] i, single R (D i) (a i)) =
      single R (HeckeCoset.piEquiv D) (∏ i, a i) := by
  classical
  ext E
  obtain ⟨E, rfl⟩ := HeckeCoset.piEquiv.surjective E
  rw [piTensorLinearEquiv_tprod_apply]
  simp only [single_apply, EmbeddingLike.apply_eq_iff_eq, funext_iff, Finset.prod_ite_zero,
    Finset.mem_univ, true_implies]

variable [∀ i, IsHeckeTriple (Δ i) (H i) (H i)]

/-- The structure constants of a finite product are the tensors of the structure constants of the
factors. -/
theorem piTensorLinearEquiv_structureConstants (D E : ∀ i, HeckeCoset (Δ i) (H i) (H i)) :
    piTensorLinearEquiv R
        (⨂ₜ[R] i, structureConstants R (H i) (H i) (H i) (D i).rep (E i).rep) =
      structureConstants R (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H)
        (Subgroup.pi Set.univ H) (HeckeCoset.piEquiv D).rep (HeckeCoset.piEquiv E).rep := by
  ext F
  obtain ⟨F, rfl⟩ := HeckeCoset.piEquiv.surjective F
  rw [piTensorLinearEquiv_tprod_apply, structureConstants_apply,
    multiplicity_doubleCoset_congr_first _ _ _ _ _ (HeckeCoset.rep_piEquiv_mem_doubleCoset _),
    multiplicity_doubleCoset_congr_second _ _ _ _ _ (HeckeCoset.rep_piEquiv_mem_doubleCoset _),
    multiplicity_doubleCoset_congr _ _ (HeckeCoset.rep_piEquiv_mem_doubleCoset _),
    multiplicity_pi, Nat.cast_prod]
  simp only [structureConstants_apply]

/-- **The Hecke product of pure tensors is computed in the factors.** -/
theorem piTensorLinearEquiv_tprod_mul (f g : ∀ i, 𝕋 (Δ i) (H i) R) :
    piTensorLinearEquiv R (⨂ₜ[R] i, f i * g i) =
      piTensorLinearEquiv R (⨂ₜ[R] i, f i) * piTensorLinearEquiv R (⨂ₜ[R] i, g i) := by
  -- both sides are multilinear in `f` and in `g`, so basis elements suffice
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, so `Finsupp.basisSingleOne` is a basis of it
  let b (i : ι) : Module.Basis (HeckeCoset (Δ i) (H i) (H i)) R (𝕋 (Δ i) (H i) R) :=
    Finsupp.basisSingleOne
  have hb (i : ι) (D : HeckeCoset (Δ i) (H i) (H i)) : b i D = single R D 1 := by
    classical
    ext E
    exact (DFunLike.congr_fun (congrFun Finsupp.coe_basisSingleOne D) E).trans
      (Finsupp.single_apply.trans (by simp only [single_apply, eq_comm]))
  let φ := (piTensorLinearEquiv (Δ := Δ) (H₁ := H) (H₂ := H) R).toLinearMap.compMultilinearMap
    (PiTensorProduct.tprod R)
  have hbasis (D E : ∀ i, HeckeCoset (Δ i) (H i) (H i)) :
      φ (fun i ↦ b i (D i) * b i (E i)) = φ (fun i ↦ b i (D i)) * φ fun i ↦ b i (E i) := by
    simp only [φ, hb, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
      single_mul_single, one_smul, piTensorLinearEquiv_structureConstants,
      piTensorLinearEquiv_tprod_single, Finset.prod_const_one]
  have hleft (E : ∀ i, HeckeCoset (Δ i) (H i) (H i)) :
      φ.compLinearMap (fun i ↦ LinearMap.mulRight R (b i (E i))) =
        (LinearMap.mulRight R (φ fun i ↦ b i (E i))).compMultilinearMap φ :=
    Module.Basis.ext_multilinear b fun D ↦ hbasis D E
  have hright : φ.compLinearMap (fun i ↦ LinearMap.mulLeft R (f i)) =
      (LinearMap.mulLeft R (φ f)).compMultilinearMap φ :=
    Module.Basis.ext_multilinear b fun E ↦ congrArg (fun ψ ↦ ψ f) (hleft E)
  exact congrArg (fun ψ ↦ ψ g) hright

/-- **The Hecke ring of a finite product is the tensor product of the Hecke rings of the factors**,
as an algebra over the commutative semiring `R` of coefficients. The tensor `⨂ [H i g_i H i]`
corresponds to the double coset of `g` (`piTensorAlgEquiv_tprod_single`). -/
noncomputable def piTensorAlgEquiv :
    (⨂[R] i, 𝕋 (Δ i) (H i) R) ≃ₐ[R]
      𝕋 (Submonoid.pi Set.univ Δ) (Subgroup.pi Set.univ H) R :=
  AlgEquiv.ofLinearEquiv (piTensorLinearEquiv R) fun x y ↦ by
    induction x using PiTensorProduct.induction_on with
    | add x₁ x₂ h₁ h₂ => rw [_root_.add_mul, map_add, h₁, h₂, map_add, _root_.add_mul]
    | smul_tprod r f =>
      induction y using PiTensorProduct.induction_on with
      | add y₁ y₂ h₁ h₂ => rw [_root_.mul_add, map_add, h₁, h₂, map_add, _root_.mul_add]
      | smul_tprod s g =>
        rw [PiTensorProduct.smul_tprod_mul_smul_tprod, map_smul, map_smul, map_smul,
          smul_mul_smul_comm]
        exact congrArg _ (piTensorLinearEquiv_tprod_mul R f g)

/-- `piTensorAlgEquiv` acts as `piTensorLinearEquiv`. -/
-- Not `@[simp]`: the ring-homomorphism lemmas apply to `piTensorAlgEquiv` only.
theorem piTensorAlgEquiv_apply (x : ⨂[R] i, 𝕋 (Δ i) (H i) R) :
    piTensorAlgEquiv R x = piTensorLinearEquiv R x :=
  (rfl)

/-- The coefficients of the image of a pure tensor `⨂ f i` are the products of the coefficients of
the `f i`. -/
@[simp]
theorem piTensorAlgEquiv_tprod_apply (f : ∀ i, 𝕋 (Δ i) (H i) R)
    (D : ∀ i, HeckeCoset (Δ i) (H i) (H i)) :
    piTensorAlgEquiv R (⨂ₜ[R] i, f i) (HeckeCoset.piEquiv D) = ∏ i, f i (D i) :=
  piTensorLinearEquiv_tprod_apply R f D

/-- `piTensorAlgEquiv` sends `⨂ [D i]` to the basis element of the product double coset. -/
@[simp]
theorem piTensorAlgEquiv_tprod_single (D : ∀ i, HeckeCoset (Δ i) (H i) (H i)) (a : ι → R) :
    piTensorAlgEquiv R (⨂ₜ[R] i, single R (D i) (a i)) =
      single R (HeckeCoset.piEquiv D) (∏ i, a i) :=
  piTensorLinearEquiv_tprod_single R D a

end Tensor

section Top

variable [Fintype ι] (R : Type*) [CommSemiring R]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (H i) (H i)]

/-- **The Hecke ring of `∏ H i` in the whole group `∀ i, G i`** is the tensor product of the Hecke
rings of the `H i` in the `G i`: the case `Δ i = G i` of `piTensorAlgEquiv`. -/
noncomputable def piTensorTopAlgEquiv :
    (⨂[R] i, 𝕋 (⊤ : Submonoid (G i)) (H i) R) ≃ₐ[R]
      𝕋 (⊤ : Submonoid (∀ i, G i)) (Subgroup.pi Set.univ H) R :=
  (piTensorAlgEquiv R).trans (submonoidCongr R (Submonoid.pi_top Set.univ))

/-- `piTensorTopAlgEquiv` sends `⨂ [H i g_i H i]` to the double coset of `g`. -/
@[simp]
theorem piTensorTopAlgEquiv_tprod_single_mk (g : ∀ i, (⊤ : Submonoid (G i))) (a : ι → R) :
    piTensorTopAlgEquiv R (⨂ₜ[R] i, single R (HeckeCoset.mk (H i) (H i) (g i)) (a i)) =
      single R (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H)
        ⟨fun i ↦ g i, Submonoid.mem_top _⟩) (∏ i, a i) := by
  rw [piTensorTopAlgEquiv, AlgEquiv.trans_apply, piTensorAlgEquiv_tprod_single,
    submonoidCongr_single, HeckeCoset.piEquiv_mk, HeckeCoset.map_mk]
  exact congrArg (single R · _) (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- The coefficient of the double coset of `g` in the image of `⨂ f i` is the product of the
coefficients of the `H i g_i H i` in the `f i`. -/
@[simp]
theorem piTensorTopAlgEquiv_tprod_apply_mk (f : ∀ i, 𝕋 (⊤ : Submonoid (G i)) (H i) R)
    (g : (⊤ : Submonoid (∀ i, G i))) :
    piTensorTopAlgEquiv R (⨂ₜ[R] i, f i)
        (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H) g) =
      ∏ i, f i (HeckeCoset.mk (H i) (H i) ⟨g.val i, Submonoid.mem_top _⟩) := by
  have hg : HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H) g =
      (HeckeCoset.piEquiv fun i ↦ HeckeCoset.mk (H i) (H i)
        (⟨g.val i, Submonoid.mem_top _⟩ : (⊤ : Submonoid (G i)))).map
          (Submonoid.pi_top (M := G) Set.univ).le le_rfl le_rfl := by
    rw [HeckeCoset.piEquiv_mk, HeckeCoset.map_mk]
    exact HeckeCoset.mk_congr_val (by simp only [Submonoid.coe_inclusion])
  rw [hg, piTensorTopAlgEquiv, AlgEquiv.trans_apply, submonoidCongr_apply_map,
    piTensorAlgEquiv_tprod_apply]

end Top

section Commutativity

variable [Finite ι] (R : Type*) [CommSemiring R]

/-- **The Hecke ring of a finite product is commutative when those of the factors are.** -/
theorem mul_comm_pi [∀ i, IsHeckeTriple (Δ i) (H i) (H i)]
    (h : ∀ i, ∀ f g : 𝕋 (Δ i) (H i) R, f * g = g * f)
    (f g : 𝕋 (Submonoid.pi Set.univ Δ) (Subgroup.pi Set.univ H) R) : f * g = g * f := by
  cases nonempty_fintype ι
  let (i : ι) : CommSemiring (𝕋 (Δ i) (H i) R) :=
    { instSemiringHeckeRing R with mul_comm := h i }
  obtain ⟨x, rfl⟩ := (piTensorAlgEquiv R).surjective f
  obtain ⟨y, rfl⟩ := (piTensorAlgEquiv R).surjective g
  rw [← map_mul, ← map_mul]
  exact congrArg _ (_root_.mul_comm x y)

/-- **The Hecke ring of `∏ H i` in the whole group `∀ i, G i` is commutative** when those of the
`H i` in the `G i` are. -/
theorem mul_comm_top_pi [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (H i) (H i)]
    (h : ∀ i, ∀ f g : 𝕋 (⊤ : Submonoid (G i)) (H i) R, f * g = g * f)
    (f g : 𝕋 (⊤ : Submonoid (∀ i, G i)) (Subgroup.pi Set.univ H) R) : f * g = g * f :=
  (submonoidCongr R (Submonoid.pi_top (M := G) Set.univ)).symm.injective (by
    rw [map_mul, map_mul, mul_comm_pi R h])

end Commutativity

end HeckeCosetModule
