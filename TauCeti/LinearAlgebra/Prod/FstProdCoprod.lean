/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Prod


/-!
# A lower triangular block with identity first coordinate

The map `(x, z) ↦ (x, A x + B z)` is the shear of `id × B`. Its kernel, cokernel,
index and range are expressed through `B`.
-/

public section

namespace LinearMap

universe u v w x

section Semiring

variable {K : Type u} [Semiring K]
variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommMonoid C] [Module K C]
variable [AddCommMonoid Eminus] [Module K Eminus]
variable [AddCommMonoid Eplus] [Module K Eplus]

/-- The block map `(x, z) ↦ (x, A x + B z)` from `C × Eminus` to `C × Eplus`, with identity
first coordinate. -/
def fstProdCoprod (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    C × Eminus →ₗ[K] C × Eplus :=
  (LinearMap.fst K C Eminus).prod (A.coprod B)

/-- The block keeps the first coordinate and applies `A` and `B` to the second. -/
@[simp]
theorem fstProdCoprod_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    fstProdCoprod A B p = (p.1, A p.1 + B p.2) := by
  simp [fstProdCoprod]

/-- The kernel of the full block is canonically the kernel of its map `B`. -/
noncomputable def kerFstProdCoprodEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.ker (fstProdCoprod A B) ≃ₗ[K] LinearMap.ker B :=
  (LinearEquiv.ofEq _ _ (by
    ext p
    simp only [LinearMap.mem_ker, fstProdCoprod_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, Prod.mk_eq_zero]
    exact and_congr_right fun h => by rw [h, map_zero, zero_add])).trans
    (LinearMap.kerProdMapEquivOfInjective (f := LinearMap.id) B Function.injective_id)

/-- The kernel equivalence extracts the second coordinate. -/
@[simp]
theorem kerFstProdCoprodEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (p : LinearMap.ker (fstProdCoprod A B)) : (kerFstProdCoprodEquiv A B p).val = p.val.snd := by
  simp [kerFstProdCoprodEquiv]

/-- The inverse kernel equivalence inserts a zero first coordinate. -/
@[simp]
theorem kerFstProdCoprodEquiv_symm_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (p : LinearMap.ker B) : ((kerFstProdCoprodEquiv A B).symm p).val = (0, p.val) := by
  simp [kerFstProdCoprodEquiv]


end Semiring

section AddCancelCommMonoid

variable {K : Type u} [Semiring K]
variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommMonoid C] [Module K C]
variable [AddCommMonoid Eminus] [Module K Eminus]
variable [AddCancelCommMonoid Eplus] [Module K Eplus]

/-- The block is injective exactly when `B` is, using only cancellation in the target. -/
theorem fstProdCoprod_injective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Injective (fstProdCoprod A B) ↔ Function.Injective B := by
  constructor
  · intro h z z' hz
    have hp := h (show fstProdCoprod A B (0, z) = fstProdCoprod A B (0, z') by simp [hz])
    exact congrArg Prod.snd hp
  · intro h p q hp
    have hx : p.1 = q.1 := congrArg (fun t : C × Eplus => t.1) hp
    have hz : A p.1 + B p.2 = A q.1 + B q.2 := congrArg (fun t : C × Eplus => t.2) hp
    apply Prod.ext hx
    apply h
    exact add_left_cancel (by simpa only [hx] using hz)

end AddCancelCommMonoid

section AddCommGroup

variable {K : Type u} [Semiring K]
variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommMonoid C] [Module K C]
variable [AddCommMonoid Eminus] [Module K Eminus]
variable [AddCommGroup Eplus] [Module K Eplus]

/-- The full block is the shear `(x, y) ↦ (x, y + A x)` composed with `id × B`. -/
theorem fstProdCoprod_eq_skewProd_comp_prodMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    fstProdCoprod A B =
      ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).toLinearMap ∘ₗ
        LinearMap.id.prodMap B := by
  refine LinearMap.ext fun p => ?_
  simp [add_comm]

/-- The block is surjective exactly when `B` is. -/
theorem fstProdCoprod_surjective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Surjective (fstProdCoprod A B) ↔ Function.Surjective B := by
  rw [fstProdCoprod_eq_skewProd_comp_prodMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, LinearMap.coe_prodMap, LinearMap.id_coe, Prod.map_surjective]
  exact and_iff_right Function.surjective_id

/-- The block is bijective exactly when `B` is. -/
theorem fstProdCoprod_bijective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Bijective (fstProdCoprod A B) ↔ Function.Bijective B :=
  and_congr (fstProdCoprod_injective_iff A B) (fstProdCoprod_surjective_iff A B)

/-- The range of the block is the shear image of `C × range B`. -/
theorem range_fstProdCoprod (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.range (fstProdCoprod A B) =
      (LinearMap.range (LinearMap.id.prodMap B)).map
        ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).toLinearMap := by
  rw [fstProdCoprod_eq_skewProd_comp_prodMap, LinearMap.range_comp]

/-- A target is realized precisely when its sheared added coordinate lies in the range of `B`. -/
theorem mem_range_fstProdCoprod_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) :
    y ∈ LinearMap.range (fstProdCoprod A B) ↔ y.2 - A y.1 ∈ LinearMap.range B := by
  simp [range_fstProdCoprod, LinearMap.range_prodMap, Submodule.mem_map_equiv]

/-- A solution for the second coordinate gives the prescribed block value. -/
theorem fstProdCoprod_mk_eq_of_eq_sub (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) (z : Eminus) (hz : B z = y.2 - A y.1) :
    fstProdCoprod A B (y.1, z) = y := by
  rw [fstProdCoprod_apply, hz, add_sub_cancel]

/-- The shear `(x, y) ↦ (x, A x + y)` conjugates the full block to `id × B`. -/
private theorem skewProd_symm_comp_fstProdCoprod (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).symm.toLinearMap ∘ₗ
        fstProdCoprod A B = LinearMap.id.prodMap B ∘ₗ (LinearEquiv.refl K (C ×
          Eminus)).toLinearMap := by
  rw [fstProdCoprod_eq_skewProd_comp_prodMap, ← LinearMap.comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id]



end AddCommGroup

section Ring

variable {K : Type u} [Ring K]
variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommGroup C] [Module K C]
variable [AddCommGroup Eminus] [Module K Eminus]
variable [AddCommGroup Eplus] [Module K Eplus]

/-- The cokernel of the block is canonically the cokernel of the map `B`. -/
noncomputable def cokerFstProdCoprodEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    ((C × Eplus) ⧸ LinearMap.range (fstProdCoprod A B)) ≃ₗ[K] Eplus ⧸ LinearMap.range B :=
  (LinearMap.cokerEquivOfComp _ _ (skewProd_symm_comp_fstProdCoprod A B)).trans
    (LinearMap.cokerProdMapEquivOfSurjective (f := LinearMap.id) B Function.surjective_id)

/-- The cokernel equivalence sends a class to its sheared second coordinate. -/
@[simp] theorem cokerFstProdCoprodEquiv_mk (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) :
    cokerFstProdCoprodEquiv A B (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y.2 - A y.1) := by
  simp [cokerFstProdCoprodEquiv]

/-- The inverse cokernel equivalence inserts a zero first coordinate. -/
@[simp] theorem cokerFstProdCoprodEquiv_symm_mk (A : C →ₗ[K] Eplus)
    (B : Eminus →ₗ[K] Eplus) (y : Eplus) :
    (cokerFstProdCoprodEquiv A B).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (0, y) := by
  simp [cokerFstProdCoprodEquiv]

/-- The block and `B` have the same index. -/
theorem index_fstProdCoprod (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    (fstProdCoprod A B).index = B.index := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (kerFstProdCoprodEquiv A B).finrank_eq, (cokerFstProdCoprodEquiv A B).finrank_eq]



end Ring

end LinearMap
