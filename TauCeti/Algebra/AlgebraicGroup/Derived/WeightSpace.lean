/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Character
public import TauCeti.Algebra.AlgebraicGroup.Derived.FreeBaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights.BaseChange

/-!
# The derived subgroup fixes weight vectors

Let `G = Spec H` be an affine group and `V` a representation of `G`. A weight vector of `V`, a
vector `v` with coaction `v ↦ v ⊗ c` for a group-like element `c` of `H`, spans a line on which
`G` acts through the character `c`. Every character is trivial on the derived subgroup `G_der`
(`GroupLike.mapGroupLike_derivedDefiningIdeal_eq_one`), so `G_der` fixes every weight vector, and
hence every vector in the span of the weight vectors. In particular a one-dimensional
representation factors through `G / G_der`.

The vectors fixed by `G_der` are the weight space of the trivial character of `G_der`, in the
sense of `TauCeti.HopfIdeal.weightSpace`. This notion is scheme-theoretic: it is tested on the
restriction of the coaction to `G_der`, not on rational points.

Characters often exist only after extending scalars to a splitting field `K`, while the vector of
interest is defined over `k`. Formation of the derived subgroup commutes with free base change
(`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_derivedDefiningIdeal`), and a closed subgroup fixes
`v` exactly when its base change fixes `1 ⊗ v`
(`TauCeti.HopfIdeal.one_tmul_mem_baseChangeHopfIdeal_weightSpace_one_iff`). So if `1 ⊗ v` lies
in the span of the weight vectors of `K ⊗[k] V`, then `G_der` fixes `v` over `k`.

This is the step that turns a highest-weight computation into derived monodromy: when every
highest weight occurring in a vector is orthogonal to every coroot, the simple modules involved
are one-dimensional over a splitting field, so the derived group fixes the vector (Gleason, Lim
and Xu, end of the proof of Theorem 5.8(2)).

## Main declarations

* `GroupLike.weightSpace_le_derivedDefiningIdeal_weightSpace_one`: the derived subgroup fixes
  every weight vector.
* `TauCeti.CommHopfAlgCat.iSup_weightSpace_le_derivedDefiningIdeal_weightSpace_one`: the derived
  subgroup fixes the span of the weight vectors.
* `TauCeti.CommHopfAlgCat.derivedDefiningIdeal_weightSpace_one_eq_top_of_finrank_eq_one`: a
  one-dimensional representation factors through the quotient by the derived subgroup.
* `TauCeti.CommHopfAlgCat.one_tmul_mem_derivedDefiningIdeal_weightSpace_one_iff`: the derived
  subgroup fixes `v` exactly when the derived subgroup of a free nonzero base change fixes
  `1 ⊗ v`.
* `TauCeti.CommHopfAlgCat.mem_derivedDefiningIdeal_weightSpace_one_of_one_tmul_mem_iSup`: if
  `1 ⊗ v` lies in the span of the weight vectors after free base change, the derived subgroup
  fixes `v`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6d.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, proof of Theorem 5.8(2).
-/

public section

open scoped TensorProduct
open TauCeti

universe u v w x

namespace GroupLike

open TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
variable {V : Type w} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **The derived subgroup fixes every weight vector.** -/
theorem weightSpace_le_derivedDefiningIdeal_weightSpace_one (c : GroupLike R H) :
    c.weightSpace (M := V) ≤ (derivedDefiningIdeal (R := R) H).weightSpace V 1 := by
  simpa using (derivedDefiningIdeal (R := R) H).weightSpace_le_weightSpace_mapGroupLike
    (V := V) c

end GroupLike

namespace TauCeti.CommHopfAlgCat

section WeightVectors

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
variable (V : Type w) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **The derived subgroup fixes the span of the weight vectors.** -/
theorem iSup_weightSpace_le_derivedDefiningIdeal_weightSpace_one :
    ⨆ c : GroupLike R H, c.weightSpace (M := V) ≤
      (derivedDefiningIdeal (R := R) H).weightSpace V 1 :=
  iSup_le GroupLike.weightSpace_le_derivedDefiningIdeal_weightSpace_one

end WeightVectors

section OneDimensional

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]

/-- The derived subgroup fixes every one-dimensional subrepresentation. -/
theorem _root_.TauCeti.Subcomodule.toSubmodule_le_derivedDefiningIdeal_weightSpace_one
    (L : Subcomodule k H V) (hL : Module.finrank k L.toSubmodule = 1) :
    L.toSubmodule ≤ (derivedDefiningIdeal (R := k) H).weightSpace V 1 :=
  have ⟨c, hc, _⟩ := L.existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one hL
  hc.trans (GroupLike.weightSpace_le_derivedDefiningIdeal_weightSpace_one c)

variable (V) in
/-- **A one-dimensional representation factors through `G / G_der`.** The derived subgroup acts
trivially on a one-dimensional representation. -/
theorem derivedDefiningIdeal_weightSpace_one_eq_top_of_finrank_eq_one
    (hV : Module.finrank k V = 1) :
    (derivedDefiningIdeal (R := k) H).weightSpace V 1 = ⊤ := by
  refine top_le_iff.mp ?_
  simpa using (⊤ : Subcomodule k H V).toSubmodule_le_derivedDefiningIdeal_weightSpace_one
    (by rwa [Subcomodule.top_toSubmodule, finrank_top])

end OneDimensional

section BaseChange

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k}
variable {V : Type x} [AddCommGroup V] [Module k V] [Comodule k H V]

attribute [local instance] Comodule.baseChange

/-- **Descent of vectors fixed by the derived subgroup.** For a free nonzero `K / k`, such as a
field extension, the derived subgroup fixes `v` exactly when the derived subgroup of the base
change fixes `1 ⊗ v`. -/
theorem one_tmul_mem_derivedDefiningIdeal_weightSpace_one_iff [Module.Free k K] [Nontrivial K]
    (v : V) :
    (1 : K) ⊗ₜ[k] v ∈
        (derivedDefiningIdeal (R := K) (baseChange (K := K) H)).weightSpace (K ⊗[k] V) 1 ↔
      v ∈ (derivedDefiningIdeal (R := k) H).weightSpace V 1 := by
  rw [← baseChangeHopfIdeal_derivedDefiningIdeal,
    HopfIdeal.one_tmul_mem_baseChangeHopfIdeal_weightSpace_one_iff]

/-- **The derived subgroup fixes vectors spanned by weight vectors after base change.** If, over a
free nonzero `K / k` such as a splitting field, `1 ⊗ v` lies in the span of the weight vectors of
`K ⊗[k] V`, then the derived subgroup fixes `v`. -/
theorem mem_derivedDefiningIdeal_weightSpace_one_of_one_tmul_mem_iSup [Module.Free k K]
    [Nontrivial K] {v : V}
    (hv : (1 : K) ⊗ₜ[k] v ∈
      ⨆ c : GroupLike K (baseChange (K := K) H), c.weightSpace (M := K ⊗[k] V)) :
    v ∈ (derivedDefiningIdeal (R := k) H).weightSpace V 1 :=
  (one_tmul_mem_derivedDefiningIdeal_weightSpace_one_iff v).mp
    (iSup_weightSpace_le_derivedDefiningIdeal_weightSpace_one _ hv)

end BaseChange

end TauCeti.CommHopfAlgCat
