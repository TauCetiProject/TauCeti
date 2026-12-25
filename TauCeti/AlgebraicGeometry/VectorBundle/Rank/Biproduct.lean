/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# The rank of a finite direct sum of finite locally free sheaves

If an `𝒪_X`-module is the biproduct of a finite family `N i`, its sections over every open `U` are
the product of the modules `Γ(N i, U)`. For finite locally free sheaves it follows that the rank of
the biproduct at every point is the sum of the ranks. For two summands this is
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_biprod_apply`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivPi`: the sections of a finite biproduct are
  the product of the sections of the summands.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_sum_of_isBilimit`: the rank of a
  finite biproduct is the sum of the ranks.
-/

public section

open CategoryTheory Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {ι : Type*} [Fintype ι] {N : ι → X.Modules} {b : Bicone N}

/-- The sections over `U` of a finite biproduct of `𝒪_X`-modules are the product of the sections of
the summands, through the projections. -/
def sectionsLinearEquivPi (hb : b.IsBilimit) (U : X.Opens) :
    Γ(b.pt, U) ≃ₗ[Γ(X, U)] ∀ i, Γ(N i, U) where
  toFun s i := (b.π i).app U s
  map_add' s t := by ext i; simp
  map_smul' r s := by ext i; simp
  invFun t := ∑ i, (b.ι i).app U (t i)
  left_inv s := by
    -- Evaluate the identity `∑ i, π i ≫ ι i = 𝟙` at `s`.
    let ev : (b.pt ⟶ b.pt) →+ Γ(b.pt, U) :=
      { toFun f := f.app U s, map_zero' := by simp, map_add' f g := by simp }
    simpa [ev, map_sum] using congrArg ev (IsBilimit.total hb)
  right_inv t := by
    classical
    ext i
    have h (j : ι) : (b.π i).app U ((b.ι j).app U (t j)) = if j = i then t i else 0 := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
      split_ifs with hij
      · subst hij
        simp
      · simp [bicone_ι_π_ne b hij]
    simp [map_sum, h]

@[simp]
theorem sectionsLinearEquivPi_apply (hb : b.IsBilimit) (U : X.Opens) (s : Γ(b.pt, U)) (i : ι) :
    sectionsLinearEquivPi hb U s i = (b.π i).app U s :=
  (rfl)

@[simp]
theorem sectionsLinearEquivPi_symm_apply (hb : b.IsBilimit) (U : X.Opens) (t : ∀ i, Γ(N i, U)) :
    (sectionsLinearEquivPi hb U).symm t = ∑ i, (b.ι i).app U (t i) :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules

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
          (((Scheme.Modules.sectionsFunctor U).mapIso e).toLinearEquiv.trans
            (Scheme.Modules.sectionsLinearEquivPi hb U))) _
    _ = ∑ i, (E i).rank x := by
        rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl fun i _ ↦
          (E i).rankAtStalk_sections_primeIdealOf hU ⟨x, hxU⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
