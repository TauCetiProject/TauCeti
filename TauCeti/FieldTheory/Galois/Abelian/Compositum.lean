/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Restriction

/-!
# Trivial conjugation on an abelian compositum

For normal extensions `L/F` and `A/F` with `Gal(A/F)` commutative,
`IntermediateField.commutatorElement_sup_restrictScalars_eq_one` shows that the image of
`Gal(L ⊔ A / L)` in `Gal(L ⊔ A / F)` is central. In the Galois setting this makes the
conjugation action of `Gal(L/F)` on `Gal(L ⊔ A / L)` trivial.
`IntermediateField.commutatorElement_restrictScalars_mem_fixingSubgroup_sup` is the same fact
inside an ambient extension `E / F`: the commutator of an automorphism of `E / F` with one of
`E / L` fixes `L ⊔ A` pointwise.
-/

public section

namespace IntermediateField
open scoped commutatorElement

/-- If `L/F` and `A/F` are normal and `Gal(A/F)` is commutative, each automorphism of `L ⊔ A`
over `L` commutes with every automorphism of `L ⊔ A` over `F`. Thus in the Galois setting any
lift of an element of `Gal(L/F)` acts trivially by conjugation on `Gal(L ⊔ A / L)`.
See Fakhruddin–Khare–Patrikis, *Lifting and automorphy of reducible mod p Galois representations
over global fields*, Lemma 2.1 (arXiv:2008.12593v5). -/
theorem commutatorElement_sup_restrictScalars_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] (L A : IntermediateField F E) [Normal F L] [Normal F A]
    [IsMulCommutative Gal(A/F)] (σ : Gal(↑(L ⊔ A)/F))
    (τ : Gal(↑(L ⊔ A)/↥(L.restrict (le_sup_left : L ≤ L ⊔ A)))) :
    ⁅σ, τ.restrictScalars F⁆ = 1 := by
  let : Algebra L ↑(L ⊔ A) := (inclusion le_sup_left).toAlgebra
  have : IsScalarTower F L ↑(L ⊔ A) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((inclusion le_sup_left : L →ₐ[F] ↑(L ⊔ A)).commutes x).symm
  have hL : (restrictNormalHomSupProd L A (τ.restrictScalars F)).1 = 1 := by
    simp only [restrictNormalHomSupProd_apply]
    apply (AlgEquiv.restrictNormal_eq_one_iff_algebraMap F L ↑(L ⊔ A) _).2
    intro x
    let xL : L.restrict (le_sup_left : L ≤ L ⊔ A) := ⟨inclusion le_sup_left x, x, rfl⟩
    -- Both algebra maps send the representative to its inclusion in the compositum.
    have hx : algebraMap L ↑(L ⊔ A) x =
        algebraMap ↥(L.restrict (le_sup_left : L ≤ L ⊔ A)) ↑(L ⊔ A) xL :=
      rfl
    rw [hx]
    exact τ.commutes xL
  apply restrictNormalHomSupProd_injective L A
  rw [map_commutatorElement, map_one, commutatorElement_eq_one_iff_mul_comm]
  exact Prod.ext (by simp only [Prod.fst_mul, hL, mul_one, one_mul])
    (by simpa only [Prod.snd_mul] using mul_comm' _ _)

/-- If `L/F` and `A/F` are normal and `Gal(A/F)` is commutative, then inside an ambient extension
`E / F` the commutator of any automorphism of `E / F` with an automorphism of `E / L` fixes the
compositum `L ⊔ A` pointwise. Thus `Gal(E/F)`-conjugate automorphisms of `E / L` agree on
`L ⊔ A`. -/
theorem commutatorElement_restrictScalars_mem_fixingSubgroup_sup {F E : Type*} [Field F]
    [Field E] [Algebra F E] (L A : IntermediateField F E) [Normal F L] [Normal F A]
    [IsMulCommutative Gal(A/F)] (σ : Gal(E/F)) (τ : Gal(E/L)) :
    ⁅σ, τ.restrictScalars F⁆ ∈ (L ⊔ A).fixingSubgroup := by
  have hτ : AlgEquiv.restrictNormalHom L (τ.restrictScalars F) = 1 := by
    rw [← MonoidHom.mem_ker, L.restrictNormalHom_ker]
    exact L.restrictScalars_mem_fixingSubgroup τ
  rw [fixingSubgroup_sup, ← L.restrictNormalHom_ker, ← A.restrictNormalHom_ker]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩ <;> rw [MonoidHom.mem_ker, map_commutatorElement]
  · rw [hτ, commutatorElement_one_right]
  · rw [commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _

end IntermediateField
