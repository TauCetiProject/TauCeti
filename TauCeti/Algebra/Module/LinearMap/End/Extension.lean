/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.LinearAlgebra.Exact

/-!
# Endomorphisms of an extension of modules

Let `0 → A → M → B → 0` be a short exact sequence of modules over a `k`-algebra `R`, of finite
dimension over the field `k`. The left exactness of `Hom` gives
`dim End_R(M) ≤ dim End_R(A × B)`: the split extension has the largest endomorphism algebra. If
equality holds, all the maps in the exact sequences used are onto; in particular the identity of `A`
extends to `M`, so the sequence splits.

For `R = k[X]` this compares the centralizers of a block triangular matrix and of its block diagonal
part (`TauCeti.SimilarityClass.ofEnd_blockTriangular_eq_or_finrank_end_lt`).

## Main results

* `LinearMap.finrank_end_le_finrank_end_prod_of_exact`: `dim End_R(M) ≤ dim End_R(A × B)`.
* `LinearMap.exists_comp_eq_id_of_finrank_end_prod_le`: if `dim End_R(A × B) ≤ dim End_R(M)`, then
  `A → M` has a retraction.

## References

* K. Bongartz, *On degenerations and extensions of finite dimensional modules*, Adv. Math. 121
  (1996), 245–287, for dimensions of `Hom` spaces under extensions.
-/

public section
open Module

namespace LinearMap

variable {k R A B M : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
  [AddCommGroup B] [Module k B] [Module R B] [IsScalarTower k R B]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

variable [FiniteDimensional k M] {i : A →ₗ[R] M} {p : M →ₗ[R] B}

variable (k) in
/-- The dimension count behind the results of this file: `dim End_R(M)` falls short of
`dim End_R(A × B)` by at least the codimension of the restrictions to `A` of the maps `M → A`. -/
private theorem finrank_end_add_le (hi : Function.Injective i) (h : Function.Exact i p)
    (hp : Function.Surjective p) :
    finrank k (Module.End R M) + finrank k (A →ₗ[R] A) ≤
      finrank k (Module.End R (A × B)) + finrank k (range (i.lcomp k A)) := by
  have : FiniteDimensional k A := .of_injective (i.restrictScalars k) hi
  have : FiniteDimensional k B := .of_surjective (p.restrictScalars k) hp
  -- `Hom(M, A) → End(M) → Hom(M, B)`, and the restrictions of `Hom(M, A)`, `Hom(M, B)` to `A`.
  have h₁ := (compRight k (M := M) i).finrank_eq_finrank_range_add_finrank_range_of_exact
    (compRight k p) (h.compRight_of_injective (T := k) M hi)
  have h₂ := (p.lcomp k A).finrank_eq_finrank_range_add_finrank_range_of_exact (i.lcomp k A)
    (h.lcomp_of_surjective (T := k) A hp)
  have h₃ := (p.lcomp k B).finrank_eq_finrank_range_add_finrank_range_of_exact (i.lcomp k B)
    (h.lcomp_of_surjective (T := k) B hp)
  rw [finrank_range_of_inj hi.injective_linearMapComp_left] at h₁
  rw [finrank_range_of_inj (lcomp_injective_of_surjective p hp)] at h₂ h₃
  have h₄ := (range (compRight k (M := M) p)).finrank_le
  have h₅ := (range (i.lcomp k B)).finrank_le
  have h₆ : finrank k (Module.End R (A × B)) =
      finrank k (A →ₗ[R] A) + finrank k (A →ₗ[R] B) +
        (finrank k (B →ₗ[R] A) + finrank k (B →ₗ[R] B)) := by
    rw [← finrank_prod, ← finrank_prod, ← finrank_prod]
    exact ((coprodEquiv k).symm.trans
      ((prodEquiv k).symm.prodCongr (prodEquiv k).symm)).finrank_eq
  -- `Module.End R M` is by definition `M →ₗ[R] M`, the space in which `h₁` counts dimensions;
  -- unfolding it makes the two `finrank` terms the same atom for `omega`.
  rw [show finrank k (Module.End R M) = finrank k (M →ₗ[R] M) from rfl]
  omega

/-- **The split extension has the most endomorphisms**: for a short exact sequence
`0 → A → M → B → 0` of `R`-modules of finite dimension over `k`,
`dim End_R(M) ≤ dim End_R(A × B)`. -/
theorem finrank_end_le_finrank_end_prod_of_exact (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p) :
    finrank k (Module.End R M) ≤ finrank k (Module.End R (A × B)) := by
  have h₁ := finrank_end_add_le k hi h hp
  have : FiniteDimensional k A := .of_injective (i.restrictScalars k) hi
  have h₂ := (range (i.lcomp k A)).finrank_le
  omega

/-- **Extensions with as many endomorphisms as the split one split**: if `0 → A → M → B → 0` is a
short exact sequence of `R`-modules of finite dimension over `k` with
`dim End_R(A × B) ≤ dim End_R(M)`, then `A → M` has an `R`-linear retraction. -/
theorem exists_comp_eq_id_of_finrank_end_prod_le (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (hdim : finrank k (Module.End R (A × B)) ≤ finrank k (Module.End R M)) :
    ∃ r : M →ₗ[R] A, r ∘ₗ i = .id := by
  have : FiniteDimensional k A := .of_injective (i.restrictScalars k) hi
  have h₁ := finrank_end_add_le k hi h hp
  have htop : range (i.lcomp k A) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  exact range_eq_top.1 htop .id

end LinearMap
