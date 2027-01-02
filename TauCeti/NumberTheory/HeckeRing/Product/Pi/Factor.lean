/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.NumberTheory.HeckeRing.Product.Pi.Basic

import TauCeti.RingTheory.PiTensorProduct.FiniteType

/-!
# The Hecke ring of one factor inside the Hecke ring of a finite product

Let `(G i, H i)`, for `i` in a finite type, be Hecke pairs of whole groups. The Hecke ring of
`(G i, H i)` is a subalgebra of the Hecke ring of `(∀ i, G i, ∏ H i)`, by sending `[H i g H i]` to
the double coset of the element that is `g` at `i` and the identity elsewhere. When the Hecke rings
of the factors are commutative, they generate the Hecke ring of the product.

For two factors, possibly of different kinds, see
`TauCeti/NumberTheory/HeckeRing/Product/Factor.lean`.

## Main definitions

* `HeckeCosetModule.mulSingleAlgHom`: the Hecke ring of a factor, in the Hecke ring of the product.

## Main results

* `HeckeCosetModule.mulSingleAlgHom_single_mk`: its values on double cosets.
* `HeckeCosetModule.mulSingleAlgHom_apply_mk_of_mem`,
  `HeckeCosetModule.mulSingleAlgHom_apply_mk_of_notMem`: `mulSingleAlgHom R i f`, as a function, is
  the extension by zero of `f` from the `g` with `g j ∈ H j` for all `j ≠ i`.
* `HeckeCosetModule.mulSingleAlgHom_injective`: it is injective.
* `HeckeCosetModule.eq_top_of_forall_range_mulSingleAlgHom_le`: the factors generate the Hecke ring
  of the product.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open Subgroup
open scoped HeckeCosetModule TensorProduct

namespace HeckeCosetModule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  {H : ∀ i, Subgroup (G i)} (R : Type*) [CommSemiring R]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (H i) (H i)]

/-- **The Hecke ring of a factor maps to the Hecke ring of a finite product**, by sending
`[H i g H i]` to the double coset of `Pi.mulSingle i g`. -/
noncomputable def mulSingleAlgHom (i : ι) :
    𝕋 (⊤ : Submonoid (G i)) (H i) R →ₐ[R]
      𝕋 (⊤ : Submonoid (∀ i, G i)) (Subgroup.pi Set.univ H) R :=
  (piTensorTopAlgEquiv R).toAlgHom.comp
    (PiTensorProduct.singleAlgHom (A := fun i ↦ 𝕋 (⊤ : Submonoid (G i)) (H i) R) i)

/-- `mulSingleAlgHom R i f` is the image of the pure tensor with `f` at `i` and `1` elsewhere. -/
theorem mulSingleAlgHom_eq_piTensorTopAlgEquiv (i : ι) (f : 𝕋 (⊤ : Submonoid (G i)) (H i) R) :
    mulSingleAlgHom R i f = piTensorTopAlgEquiv R (⨂ₜ[R] j,
      (Pi.mulSingle i f : ∀ j, 𝕋 (⊤ : Submonoid (G j)) (H j) R) j) :=
  (rfl)

/-- `mulSingleAlgHom` sends the double coset of `g` to that of `Pi.mulSingle i g`. -/
@[simp]
theorem mulSingleAlgHom_single_mk (i : ι) (g : (⊤ : Submonoid (G i))) (a : R) :
    mulSingleAlgHom R i (single R (HeckeCoset.mk (H i) (H i) g) a) =
      single R (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H)
        ⟨Pi.mulSingle i g.val, Submonoid.mem_top _⟩) a := by
  have h (j : ι) : (Pi.mulSingle i (single R (HeckeCoset.mk (H i) (H i) g) a) :
      ∀ j, 𝕋 (⊤ : Submonoid (G j)) (H j) R) j = single R (HeckeCoset.mk (H j) (H j)
        ⟨(Pi.mulSingle i g.val : ∀ j, G j) j, Submonoid.mem_top _⟩)
          ((Pi.mulSingle i a : ι → R) j) := by
    obtain rfl | hj := eq_or_ne j i
    · simp
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne (M := fun _ ↦ R) hj, one_def,
        HeckeCoset.one_def]
      exact congrArg (single R · 1)
        (HeckeCoset.mk_congr_val (Pi.mulSingle_eq_of_ne hj g.val).symm)
  simp only [mulSingleAlgHom_eq_piTensorTopAlgEquiv, h, piTensorTopAlgEquiv_tprod_single_mk,
    Finset.prod_pi_mulSingle', Finset.mem_univ, ite_true]

/-- The value of `mulSingleAlgHom R i f` at `g` is the value of `f` at `g i`, if `g j ∈ H j` for all
`j ≠ i`. -/
@[simp]
theorem mulSingleAlgHom_apply_mk_of_mem (i : ι) (f : 𝕋 (⊤ : Submonoid (G i)) (H i) R)
    {g : (⊤ : Submonoid (∀ i, G i))} (hg : ∀ j ≠ i, g.val j ∈ H j) :
    mulSingleAlgHom R i f (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H) g) =
      f (HeckeCoset.mk (H i) (H i) ⟨g.val i, Submonoid.mem_top _⟩) := by
  rw [mulSingleAlgHom_eq_piTensorTopAlgEquiv, piTensorTopAlgEquiv_tprod_apply_mk,
    Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    classical
    have h1 : (1 : HeckeCoset (⊤ : Submonoid (G j)) (H j) (H j)) =
        HeckeCoset.mk (H j) (H j) ⟨g.val j, Submonoid.mem_top _⟩ :=
      (HeckeCoset.mem_toSet_iff.mp (by rw [HeckeCoset.toSet_one]; exact hg j hj)).symm
    rw [Pi.mulSingle_eq_of_ne hj, one_def, single_apply, ite_eq_left h1]
  · simp

/-- The value of `mulSingleAlgHom R i f` at `g` is zero, if `g j ∉ H j` for some `j ≠ i`. -/
@[simp]
theorem mulSingleAlgHom_apply_mk_of_notMem (i : ι) (f : 𝕋 (⊤ : Submonoid (G i)) (H i) R)
    {g : (⊤ : Submonoid (∀ i, G i))} (hg : ∃ j ≠ i, g.val j ∉ H j) :
    mulSingleAlgHom R i f
      (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H) g) = 0 := by
  classical
  obtain ⟨j, hj, hgj⟩ := hg
  have h1 : (1 : HeckeCoset (⊤ : Submonoid (G j)) (H j) (H j)) ≠
      HeckeCoset.mk (H j) (H j) ⟨g.val j, Submonoid.mem_top _⟩ := fun h ↦ hgj <| by
    have hmem := HeckeCoset.mem_toSet_iff.mpr h.symm
    rwa [HeckeCoset.toSet_one] at hmem
  rw [mulSingleAlgHom_eq_piTensorTopAlgEquiv, piTensorTopAlgEquiv_tprod_apply_mk]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Pi.mulSingle_eq_of_ne hj, one_def, single_apply, ite_eq_right h1]

/-- The value of `mulSingleAlgHom R i f` at `Pi.mulSingle i x` is the value of `f` at `x`. -/
@[simp]
theorem mulSingleAlgHom_apply_mk_mulSingle (i : ι) (f : 𝕋 (⊤ : Submonoid (G i)) (H i) R)
    (x : G i) :
    mulSingleAlgHom R i f (HeckeCoset.mk (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ H)
        ⟨Pi.mulSingle i x, Submonoid.mem_top _⟩) =
      f (HeckeCoset.mk (H i) (H i) ⟨x, Submonoid.mem_top _⟩) := by
  have hx (j : ι) (hj : j ≠ i) : (Pi.mulSingle i x : ∀ j, G j) j ∈ H j := by
    rw [Pi.mulSingle_eq_of_ne hj]
    exact one_mem _
  rw [mulSingleAlgHom_apply_mk_of_mem R i f hx]
  exact congrArg f (HeckeCoset.mk_congr_val (Pi.mulSingle_eq_same i x))

/-- The Hecke ring of a factor embeds in the Hecke ring of a finite product. -/
theorem mulSingleAlgHom_injective (i : ι) :
    Function.Injective (mulSingleAlgHom R i : 𝕋 (⊤ : Submonoid (G i)) (H i) R →ₐ[R] _) :=
  fun f f' h ↦ by
    ext D
    induction D using HeckeCoset.induction with | h g =>
    rw [← mulSingleAlgHom_apply_mk_mulSingle R i f, h, mulSingleAlgHom_apply_mk_mulSingle]

/-- **The Hecke ring of a finite product is generated by those of the factors**, when these are
commutative: a subalgebra that contains the Hecke ring of every factor is the whole ring. -/
theorem eq_top_of_forall_range_mulSingleAlgHom_le
    (hcomm : ∀ i, ∀ f g : 𝕋 (⊤ : Submonoid (G i)) (H i) R, f * g = g * f)
    {U : Subalgebra R (𝕋 (⊤ : Submonoid (∀ i, G i)) (Subgroup.pi Set.univ H) R)}
    (hU : ∀ i, (mulSingleAlgHom (H := H) R i).range ≤ U) : U = ⊤ := by
  let (i : ι) : CommSemiring (𝕋 (⊤ : Submonoid (G i)) (H i) R) :=
    { instSemiringHeckeRing R with mul_comm := hcomm i }
  have h : U.comap (piTensorTopAlgEquiv (H := H) R).toAlgHom = ⊤ :=
    PiTensorProduct.eq_top_of_forall_range_singleAlgHom_le fun i ↦
      Subalgebra.map_le.mp (by rw [← AlgHom.range_comp, ← mulSingleAlgHom]; exact hU i)
  refine top_le_iff.mp fun z _ ↦ ?_
  obtain ⟨t, rfl⟩ := (piTensorTopAlgEquiv (H := H) R).surjective z
  exact (Subalgebra.mem_comap _ _ _).mp (h ▸ Algebra.mem_top)

end HeckeCosetModule
