/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# The rank of a finite direct sum of finite locally free sheaves

The sections of a finite biproduct of `𝒪_X`-modules over an open are the product of the sections of
the summands (`AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivPi`). For finite locally free
sheaves it follows that the rank of the biproduct at every point is the sum of the ranks. For two
summands this is `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_biprod_apply`.

## Main result

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_sum_of_isBilimit`: the rank of a
  finite biproduct is the sum of the ranks.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {ι : Type*} [Fintype ι]

/-- **Additivity of the rank**: if a finite locally free sheaf `F` is the biproduct of a finite
family of finite locally free sheaves `E i`, its rank at every point is the sum of their ranks. -/
theorem rank_apply_eq_sum_of_isBilimit {E : ι → FiniteLocallyFreeSheaf X}
    {F : FiniteLocallyFreeSheaf X} {b : Bicone fun i ↦ (E i).obj} (hb : b.IsBilimit)
    (e : F.obj ≅ b.pt) (x : X) : F.rank x = ∑ i, (E i).rank x := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hE (i : ι) := (E i).obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 (E i).property U hU
  have (i : ι) := (hE i).1
  have (i : ι) := (hE i).2
  calc F.rank x = Module.rankAtStalk Γ(F.obj, U) (hU.primeIdealOf ⟨x, hxU⟩) :=
        (F.rankAtStalk_sections_primeIdealOf hU ⟨x, hxU⟩).symm
    _ = Module.rankAtStalk (∀ i, Γ((E i).obj, U)) (hU.primeIdealOf ⟨x, hxU⟩) :=
        congrFun (Module.rankAtStalk_eq_of_equiv
          ((Scheme.Modules.sectionsLinearEquiv e U).trans
            (Scheme.Modules.sectionsLinearEquivPi hb U))) _
    _ = ∑ i, (E i).rank x := by
        rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl fun i _ ↦
          (E i).rankAtStalk_sections_primeIdealOf hU ⟨x, hxU⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
