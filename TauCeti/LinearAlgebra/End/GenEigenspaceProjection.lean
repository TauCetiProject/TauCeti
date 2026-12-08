/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrdinaryProjection
import TauCeti.LinearAlgebra.End.CompositionRange

/-!
# Projections onto maximal generalized eigenspaces of finite modules

Let `M` be a module over a commutative ring `R` whose underlying type is finite, `T` an
endomorphism of `M` and `c : R`. The ordinary projector `e_{T - c} = lim (T - c) ^ n !` of
`T - c` (`Module.End.ordinaryProjection`) cuts out the summand on which `T - c` is invertible, so
the complementary idempotent

`Module.End.maxGenEigenspaceProjection T c = 1 - e_{T - c} = 1 - lim (T - c) ^ n !`

is the projection onto the maximal generalized `c`-eigenspace of `T` along that summand
(`Module.End.range_maxGenEigenspaceProjection`). It is a polynomial in `T`, so it lies in every
subalgebra containing `T` and commutes with everything commuting with `T`.

For two commuting endomorphisms `T` and `Q` and scalars `c`, `d`, the product of the two
projections is an idempotent whose range is the intersection of the maximal generalized
`c`-eigenspace of `T` and the maximal generalized `d`-eigenspace of `Q`: a vector lies in it
exactly when it is killed by some power of `T - c` and by some, possibly different, power of
`Q - d`. Its kernel is the sum of the summand on which `T - c` is invertible and the vectors of
the generalized `c`-eigenspace of `T` on which `Q - d` is invertible; neither `T - c` nor `Q - d`
need be invertible on the whole kernel. The two projections must be multiplied: the single
projection `1 - e_{(T - c)(Q - d)}` selects the vectors killed by a power of the product, which in
general is a strictly larger submodule.

These are the finite-level root selectors of ordinary Hecke theory: for the Hecke operators
`T = T_{p,1}` and `Q = Q_{p,2}` acting on spaces of Siegel modular forms with finite coefficients,
the product of the projections for `c = α + β` and `d = αβ` cuts out the summand of forms with
ordinary residual roots `α, β` at `p`. Taking generalized eigenspaces commutes with reduction
modulo an invariant submodule (`Module.End.map_maxGenEigenspace_of_surjective`).

## Main definitions

* `Module.End.maxGenEigenspaceProjection T c`: the idempotent `1 - e_{T - c}`.

## Main results

* `Module.End.maxGenEigenspaceProjection_eq_one_sub_pow_factorial`: it equals
  `1 - (T - c) ^ n !` for every `n ≥ Nat.card M`.
* `Module.End.isIdempotentElem_maxGenEigenspaceProjection`,
  `Module.End.range_maxGenEigenspaceProjection`, `Module.End.ker_maxGenEigenspaceProjection`: it
  is the projection onto `T.maxGenEigenspace c` along the ordinary part of `T - c`.
* `Commute.maxGenEigenspaceProjection_right`, `Module.End.maxGenEigenspaceProjection_mem`: it
  commutes with every endomorphism commuting with `T` and lies in every subalgebra containing `T`.
* `Module.End.maxGenEigenspaceProjection_comp_eq_comp_maxGenEigenspaceProjection`,
  `Module.End.map_maxGenEigenspace_of_surjective`: naturality for intertwining linear maps; a
  surjection intertwining `T` and `T'` carries the maximal generalized eigenspaces of `T` onto
  those of `T'`.
* `Module.End.isIdempotentElem_maxGenEigenspaceProjection_mul`,
  `Module.End.range_maxGenEigenspaceProjection_mul`,
  `Module.End.ker_maxGenEigenspaceProjection_mul`: the joint projection of two commuting
  endomorphisms is an idempotent projecting onto the intersection of the two maximal generalized
  eigenspaces.
* `Module.End.maxGenEigenspaceProjection_prodMap`: the projection of a componentwise
  endomorphism of `M × N` is componentwise.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.3 and §6.4 (the ordinary root idempotents).
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. École Norm. Sup.
  (4) 19 (1986), §1.
-/

public section

open Function LinearMap Nat

namespace Module.End

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The projection `1 - e_{T - c}` of a finite module onto the maximal generalized
`c`-eigenspace of `T`, along the summand on which `T - c` is invertible; here `e_{T - c}` is the
ordinary projector of `T - c`, the stable value of the factorial powers `(T - c) ^ n !`. If `M` is
infinite this is the junk value `1 - (T - c)`. -/
noncomputable def maxGenEigenspaceProjection (T : Module.End R M) (c : R) : Module.End R M :=
  1 - (T - algebraMap R (Module.End R M) c).ordinaryProjection

theorem maxGenEigenspaceProjection_def (T : Module.End R M) (c : R) :
    T.maxGenEigenspaceProjection c =
      1 - (T - algebraMap R (Module.End R M) c).ordinaryProjection := by
  rw [maxGenEigenspaceProjection]

/-- The projection onto a maximal generalized eigenspace of `T` commutes with every endomorphism
commuting with `T`. -/
theorem _root_.Commute.maxGenEigenspaceProjection_right {S T : Module.End R M} (h : Commute S T)
    (c : R) : Commute S (T.maxGenEigenspaceProjection c) := by
  rw [maxGenEigenspaceProjection_def, ordinaryProjection_def]
  exact (Commute.one_right S).sub_right
    ((h.sub_right (Algebra.commute_algebraMap_right c S)).pow_right _)

/-- The projection onto a maximal generalized eigenspace of `T` commutes with every endomorphism
commuting with `T`. -/
theorem _root_.Commute.maxGenEigenspaceProjection_left {S T : Module.End R M} (h : Commute T S)
    (c : R) : Commute (T.maxGenEigenspaceProjection c) S :=
  (h.symm.maxGenEigenspaceProjection_right c).symm

/-- An endomorphism commutes with its projections onto maximal generalized eigenspaces. -/
theorem commute_maxGenEigenspaceProjection (T : Module.End R M) (c : R) :
    Commute T (T.maxGenEigenspaceProjection c) :=
  (Commute.refl T).maxGenEigenspaceProjection_right c

/-- The projection onto a maximal generalized eigenspace of `T` lies in every subalgebra of
endomorphisms containing `T`. -/
theorem maxGenEigenspaceProjection_mem {S : Subalgebra R (Module.End R M)} {T : Module.End R M}
    (hT : T ∈ S) (c : R) : T.maxGenEigenspaceProjection c ∈ S := by
  rw [maxGenEigenspaceProjection_def, ordinaryProjection_def]
  exact S.sub_mem S.one_mem (S.pow_mem (S.sub_mem hT (S.algebraMap_mem c)) _)

/-- A linear map intertwining `T` and `T'` intertwines `T - c` and `T' - c`. -/
private theorem sub_algebraMap_comp_eq_comp_sub {T : Module.End R M} {T' : Module.End R N}
    {f : M →ₗ[R] N} (h : T' ∘ₗ f = f ∘ₗ T) (c : R) :
    (T' - algebraMap R (Module.End R N) c) ∘ₗ f = f ∘ₗ (T - algebraMap R (Module.End R M) c) := by
  rw [sub_comp, comp_sub, h]
  congr 1
  ext x
  simp

section Finite

variable [Finite M] {T : Module.End R M} {c : R}

/-- The projection onto the maximal generalized `c`-eigenspace is `1 - (T - c) ^ n !` for every
`n ≥ Nat.card M`. -/
theorem maxGenEigenspaceProjection_eq_one_sub_pow_factorial {n : ℕ} (hn : Nat.card M ≤ n) :
    T.maxGenEigenspaceProjection c = 1 - (T - algebraMap R (Module.End R M) c) ^ n ! := by
  rw [maxGenEigenspaceProjection_def, ordinaryProjection_eq_pow_factorial hn]

theorem isIdempotentElem_maxGenEigenspaceProjection :
    IsIdempotentElem (T.maxGenEigenspaceProjection c) :=
  isIdempotentElem_ordinaryProjection.one_sub

/-- The non-ordinary part of `T - c` is the maximal generalized `c`-eigenspace of `T`. -/
theorem ker_ordinaryProjection_sub_algebraMap :
    ker (T - algebraMap R (Module.End R M) c).ordinaryProjection = T.maxGenEigenspace c := by
  ext x
  rw [mem_ker_ordinaryProjection_iff, mem_maxGenEigenspace, Algebra.algebraMap_eq_smul_one]

/-- The range of the projection is the maximal generalized `c`-eigenspace of `T`. -/
@[simp]
theorem range_maxGenEigenspaceProjection :
    range (T.maxGenEigenspaceProjection c) = T.maxGenEigenspace c := by
  rw [maxGenEigenspaceProjection_def,
    ← isIdempotentElem_ordinaryProjection.ker_eq_range_one_sub,
    ker_ordinaryProjection_sub_algebraMap]

/-- The kernel of the projection is the ordinary part of `T - c`, on which `T - c` is
invertible. -/
theorem ker_maxGenEigenspaceProjection :
    ker (T.maxGenEigenspaceProjection c) =
      range (T - algebraMap R (Module.End R M) c).ordinaryProjection := by
  rw [maxGenEigenspaceProjection_def,
    ← isIdempotentElem_ordinaryProjection.range_eq_ker_one_sub]

/-- The projection fixes the maximal generalized `c`-eigenspace of `T`. -/
theorem maxGenEigenspaceProjection_apply_of_mem {x : M} (hx : x ∈ T.maxGenEigenspace c) :
    T.maxGenEigenspaceProjection c x = x := by
  rw [← isIdempotentElem_maxGenEigenspaceProjection.mem_range_iff,
    range_maxGenEigenspaceProjection]
  exact hx

/-- The projection is the identity exactly when `T - c` is nilpotent. -/
theorem maxGenEigenspaceProjection_eq_one_iff :
    T.maxGenEigenspaceProjection c = 1 ↔ IsNilpotent (T - algebraMap R (Module.End R M) c) := by
  rw [maxGenEigenspaceProjection_def, sub_eq_self, ordinaryProjection_eq_zero_iff]

/-- The projection vanishes exactly when `T - c` is invertible. -/
theorem maxGenEigenspaceProjection_eq_zero_iff :
    T.maxGenEigenspaceProjection c = 0 ↔ IsUnit (T - algebraMap R (Module.End R M) c) := by
  rw [maxGenEigenspaceProjection_def, sub_eq_zero, eq_comm, ordinaryProjection_eq_one_iff]

/-- The projection of the scalar `c` onto its own maximal generalized eigenspace is the
identity. -/
@[simp]
theorem maxGenEigenspaceProjection_algebraMap_self (c : R) :
    (algebraMap R (Module.End R M) c).maxGenEigenspaceProjection c = 1 :=
  maxGenEigenspaceProjection_eq_one_iff.mpr (by rw [sub_self]; exact IsNilpotent.zero)

/-- The projection of the scalar `t` onto its maximal generalized `c`-eigenspace vanishes when
`t - c` is a unit. -/
theorem maxGenEigenspaceProjection_algebraMap_of_isUnit {t : R} (h : IsUnit (t - c)) :
    (algebraMap R (Module.End R M) t).maxGenEigenspaceProjection c = 0 :=
  maxGenEigenspaceProjection_eq_zero_iff.mpr (by rw [← map_sub]; exact h.map _)

/-- Naturality: a linear map intertwining two endomorphisms of finite modules intertwines their
projections onto maximal generalized eigenspaces. -/
theorem maxGenEigenspaceProjection_comp_eq_comp_maxGenEigenspaceProjection [Finite N]
    {T' : Module.End R N} {f : M →ₗ[R] N} (h : T' ∘ₗ f = f ∘ₗ T) (c : R) :
    T'.maxGenEigenspaceProjection c ∘ₗ f = f ∘ₗ T.maxGenEigenspaceProjection c := by
  rw [maxGenEigenspaceProjection_def, maxGenEigenspaceProjection_def, sub_comp, comp_sub,
    ordinaryProjection_comp_eq_comp_ordinaryProjection
      (sub_algebraMap_comp_eq_comp_sub h c), Module.End.one_eq_id,
    Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]

/-- A surjection between finite modules intertwining `T` and `T'` carries the maximal generalized
`c`-eigenspace of `T` onto that of `T'`. In particular, taking maximal generalized eigenspaces
commutes with passing to the quotient by a `T`-stable submodule. -/
theorem map_maxGenEigenspace_of_surjective {T' : Module.End R N} {g : M →ₗ[R] N}
    (hg : Surjective g) (h : T' ∘ₗ g = g ∘ₗ T) (c : R) :
    (T.maxGenEigenspace c).map g = T'.maxGenEigenspace c := by
  have : Finite N := .of_surjective g hg
  rw [← ker_ordinaryProjection_sub_algebraMap, ← ker_ordinaryProjection_sub_algebraMap,
    map_ker_ordinaryProjection_of_surjective hg (sub_algebraMap_comp_eq_comp_sub h c)]

/-- The projection of a componentwise endomorphism of `M × N` onto a maximal generalized
eigenspace is the componentwise product of the projections. -/
theorem maxGenEigenspaceProjection_prodMap [Finite N] (T : Module.End R M) (T' : Module.End R N)
    (c : R) :
    maxGenEigenspaceProjection (T.prodMap T') c =
      (T.maxGenEigenspaceProjection c).prodMap (T'.maxGenEigenspaceProjection c) := by
  have hc : T.prodMap T' - algebraMap R (Module.End R (M × N)) c =
      (T - algebraMap R (Module.End R M) c).prodMap (T' - algebraMap R (Module.End R N) c) := by
    ext <;> simp
  rw [maxGenEigenspaceProjection_def, maxGenEigenspaceProjection_def,
    maxGenEigenspaceProjection_def, hc, ordinaryProjection_prodMap]
  ext <;> simp

/-! ### Joint projections of two commuting endomorphisms -/

variable {Q : Module.End R M} {d : R}

/-- The product of the projections onto maximal generalized eigenspaces of two commuting
endomorphisms is idempotent. -/
theorem isIdempotentElem_maxGenEigenspaceProjection_mul (h : Commute T Q) (c d : R) :
    IsIdempotentElem (T.maxGenEigenspaceProjection c * Q.maxGenEigenspaceProjection d) :=
  IsIdempotentElem.mul_of_commute
    ((h.maxGenEigenspaceProjection_right d).maxGenEigenspaceProjection_left c)
    isIdempotentElem_maxGenEigenspaceProjection isIdempotentElem_maxGenEigenspaceProjection

/-- The joint projection of two commuting endomorphisms projects onto the intersection of their
maximal generalized eigenspaces. -/
theorem range_maxGenEigenspaceProjection_mul (h : Commute T Q) (c d : R) :
    range (T.maxGenEigenspaceProjection c * Q.maxGenEigenspaceProjection d) =
      T.maxGenEigenspace c ⊓ Q.maxGenEigenspace d := by
  rw [range_mul_eq_inf_of_isCompl_ker_range _
      ((h.maxGenEigenspaceProjection_right d).maxGenEigenspaceProjection_left c)
      isIdempotentElem_maxGenEigenspaceProjection.isCompl.symm,
    range_maxGenEigenspaceProjection, range_maxGenEigenspaceProjection]

/-- The kernel of the joint projection of two commuting endomorphisms is the sum of the ordinary
part of `T - c`, on which `T - c` is invertible, and the vectors of the maximal generalized
`c`-eigenspace of `T` in the ordinary part of `Q - d`, on which `Q - d` is invertible. -/
theorem ker_maxGenEigenspaceProjection_mul (h : Commute T Q) (c d : R) :
    ker (T.maxGenEigenspaceProjection c * Q.maxGenEigenspaceProjection d) =
      range (T - algebraMap R (Module.End R M) c).ordinaryProjection ⊔
        (T.maxGenEigenspace c ⊓
          range (Q - algebraMap R (Module.End R M) d).ordinaryProjection) := by
  rw [ker_mul_eq_sup_inf_of_isIdempotentElem
      ((h.maxGenEigenspaceProjection_right d).maxGenEigenspaceProjection_left c)
      isIdempotentElem_maxGenEigenspaceProjection,
    ker_maxGenEigenspaceProjection, ker_maxGenEigenspaceProjection,
    range_maxGenEigenspaceProjection]

end Finite

end Module.End
