/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import TauCeti.Algebra.Coalgebra.Comodule.Flag.Triangular
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.CentralCharacter
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
import TauCeti.Algebra.Coalgebra.Primitive.GroupLike
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient

/-!
# Weight vectors of comodules over a cocommutative coalgebra

Let `C` be a cocommutative coalgebra over an algebraically closed field `k`. For the coordinate
Hopf algebra of an affine group this means that the group is commutative, and a comodule is a
representation of it.

* Every simple subcomodule of a `C`-comodule lies in the weight space of a group-like element of
  `C`, so every nonzero comodule has a nonzero weight vector and every finite-dimensional
  comodule has a basis with upper-triangular coefficient matrix. For groups: a commutative group
  acts on an irreducible representation through a character, every nonzero representation
  contains a stable line, and every finite-dimensional representation is trigonalizable. The
  group need not be reduced or of finite type.
* If `C = H` is moreover a Hopf algebra without nonzero primitive elements, `H` is spanned by its
  group-like elements, and every comodule is the sum of its weight spaces. For groups: a
  commutative affine group without nonzero additive characters is diagonalizable.

The second statement is the main step of the implication (c) ⇒ (a) of Milne, Theorem 12.18.
Conversely a coalgebra spanned by its group-like elements is cocommutative and has no nonzero
primitive element, so over an algebraically closed field a Hopf algebra is spanned by its
group-like elements exactly when it is cocommutative without nonzero primitive elements.

Without the hypothesis on primitive elements the weight spaces need not span: the additive group
`𝔾ₐ` is commutative, and its representation `a ↦ [[1, a], [0, 1]]` has a single stable line. The
coordinate function `a` is primitive.

## Main declarations

* `TauCeti.Subcomodule.exists_le_groupLikeWeightSpace_of_isAtom`: a simple subcomodule over a
  cocommutative coalgebra lies in a weight space.
* `TauCeti.Comodule.hasNonzeroWeightVector_of_isCocomm`: a nonzero comodule over a cocommutative
  coalgebra has a nonzero weight vector.
* `TauCeti.Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_isCocomm`: a
  finite-dimensional comodule over a cocommutative coalgebra has an upper-triangular basis with
  group-like diagonal.
* `TauCeti.Comodule.exists_coact_sub_smul_eq_tmul_of_skewPrimitive_one_eq_bot`: over a
  cocommutative Hopf algebra without nonzero primitive elements, an extension of a weight vector
  by a weight vector splits.
* `TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_of_skewPrimitive_one_eq_bot`: a cocommutative
  Hopf algebra without nonzero primitive elements is spanned by its group-like elements.
* `TauCeti.Comodule.iSup_groupLikeWeightSpace_eq_top_of_skewPrimitive_one_eq_bot`: every comodule
  over such a Hopf algebra is the sum of its weight spaces.
* `TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_iff_isCocomm_and_skewPrimitive_one_eq_bot`: a
  Hopf algebra is spanned by its group-like elements exactly when it is cocommutative without
  nonzero primitive elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.18.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} [Field k]

section Coalgebra

variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M]

/-- **A simple subcomodule over a cocommutative coalgebra lies in a weight space**, when the base
field is algebraically closed. For the coordinate Hopf algebra of a commutative affine group: the
group acts on an irreducible representation through a character. -/
theorem Subcomodule.exists_le_groupLikeWeightSpace_of_isAtom [IsAlgClosed k]
    [Coalgebra.IsCocomm k C] {S : Subcomodule k C M} (hS : IsAtom S) :
    ∃ χ : GroupLike k C, S.toSubmodule ≤ χ.weightSpace (M := M) := by
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  -- The identity of a cocommutative coalgebra is cocentral.
  obtain ⟨χ, hχ, -⟩ := Comodule.existsUnique_groupLike_corestrictCoact_eq_tmul (M := S)
    (CoalgHom.id k C) fun x ↦ by rw [Coalgebra.comm_comul]
  refine ⟨χ, fun m hm ↦ ?_⟩
  have h : (⟨m, hm⟩ : S) ∈ χ.weightSpace (M := S) := by
    rw [GroupLike.mem_weightSpace, ← hχ, Comodule.corestrictCoact_id]
  have h' := S.subtype.map_mem_groupLikeWeightSpace h
  rwa [Subcomodule.subtype_apply] at h'

namespace Comodule

/-- **A nonzero comodule over a cocommutative coalgebra has a nonzero weight vector**, when the
base field is algebraically closed. The comodule need not be finite-dimensional. For the
coordinate Hopf algebra of a commutative affine group: every nonzero representation contains a
stable line. -/
theorem hasNonzeroWeightVector_of_isCocomm [IsAlgClosed k] [Coalgebra.IsCocomm k C]
    [Nontrivial M] : HasNonzeroWeightVector k C M := by
  have : Nontrivial (Subcomodule k C M) := Subcomodule.nontrivial_iff.mpr inferInstance
  obtain ⟨S, hS, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Subcomodule k C M)).resolve_left top_ne_bot
  obtain ⟨χ, hχ⟩ := Subcomodule.exists_le_groupLikeWeightSpace_of_isAtom hS
  obtain ⟨v, hv, hv0⟩ := Subcomodule.ne_bot_iff.mp hS.ne_bot
  exact hasNonzeroWeightVector_iff.mpr
    ⟨v, χ, hv0, χ.isGroupLikeElem_val, GroupLike.mem_weightSpace.mp (hχ hv)⟩

/-- **Every finite-dimensional comodule over a cocommutative coalgebra is trigonalizable**, when
the base field is algebraically closed: it has a basis whose coefficient matrix is upper
triangular with group-like diagonal entries. For the coordinate Hopf algebra of a commutative
affine group: the group acts by upper-triangular matrices whose diagonal entries are
characters. -/
theorem exists_basis_coefficientMatrix_isUpperTriangular_of_isCocomm [IsAlgClosed k]
    [Coalgebra.IsCocomm k C] [FiniteDimensional k M] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k M),
      (coefficientMatrix (C := C) b).IsUpperTriangular ∧
        ∀ i, IsGroupLikeElem k (coefficientMatrix (C := C) b i i) :=
  exists_basis_coefficientMatrix_isUpperTriangular_of_weight_vectors
    fun _ _ _ _ _ _ ↦ hasNonzeroWeightVector_of_isCocomm

end Comodule

end Coalgebra

section HopfAlgebra

variable {H : Type v} [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

namespace Comodule

/-- **Extensions of weight vectors split** over a cocommutative Hopf algebra without nonzero
primitive elements. If `v` has coaction `v ⊗ g` and `w` has coaction `w ⊗ h + v ⊗ a` for a
group-like element `h`, then `w - c • v` is a weight vector of weight `h` for some scalar `c`. -/
theorem exists_coact_sub_smul_eq_tmul_of_skewPrimitive_one_eq_bot
    (hP : Coalgebra.skewPrimitive k (1 : H) 1 = ⊥) {v w : M} {g h a : H}
    (hh : IsGroupLikeElem k h)
    (hvg : coact (R := k) (C := H) v = v ⊗ₜ[k] g)
    (hw : coact (R := k) (C := H) w = w ⊗ₜ[k] h + v ⊗ₜ[k] a) :
    ∃ c : k, coact (R := k) (C := H) (w - c • v) = (w - c • v) ⊗ₜ[k] h := by
  obtain rfl | hv := eq_or_ne v 0
  · exact ⟨0, by simpa using hw⟩
  obtain ⟨c, rfl⟩ := (isSkewPrimitiveElem_of_coact_eq_tmul_add_tmul hv hh hvg
    hw).exists_eq_smul_sub_of_skewPrimitive_one_eq_bot hP (isGroupLikeElem_of_coact_eq_tmul hv hvg)
  refine ⟨c, ?_⟩
  rw [map_sub, map_smul, hw, hvg]
  simp only [TensorProduct.tmul_smul, TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_sub,
    TensorProduct.sub_tmul]
  abel

/-- The induction behind
`TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_of_skewPrimitive_one_eq_bot`, on the dimension of a
finite-dimensional comodule: divide by the line of a weight vector and lift the weight vectors of
the quotient. -/
private theorem iSup_groupLikeWeightSpace_eq_top_of_finrank_eq [IsAlgClosed k]
    (hP : Coalgebra.skewPrimitive k (1 : H) 1 = ⊥) (n : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M],
      Module.finrank k M = n → ⨆ g : GroupLike k H, g.weightSpace (M := M) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ _ _ hn
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact Subsingleton.elim _ _
    obtain ⟨v, g, hv, hg, hvg⟩ := hasNonzeroWeightVector_iff.mp
      (hasNonzeroWeightVector_of_isCocomm (k := k) (C := H) (M := M))
    -- The line of the weight vector `v` is a subcomodule `L`.
    let L : Subcomodule k H M := weightSpan v g hvg
    have hL : L.toSubmodule = k ∙ v := weightSpan_toSubmodule v g hvg
    have hLW : L.toSubmodule ≤ ⨆ g : GroupLike k H, g.weightSpace (M := M) := by
      rw [hL, Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_iSup_of_mem ⟨g, hg⟩ (GroupLike.mem_weightSpace.mpr hvg)
    have hlt : Module.finrank k (M ⧸ L.toSubmodule) < n := by
      have h1 := L.toSubmodule.finrank_quotient_add_finrank
      have h2 : Module.finrank k L.toSubmodule = 1 :=
        (Subcomodule.finrank_toSubmodule L).trans (weightSpan_finrank v g hvg hv)
      omega
    -- Every weight vector of the quotient lifts to a sum of weight vectors.
    rw [← sup_eq_right.mpr hLW, ← Submodule.map_mkQ_eq_top, eq_top_iff,
      ← ih _ hlt (M ⧸ L.toSubmodule) rfl]
    refine iSup_le fun h q hq ↦ ?_
    obtain ⟨w, rfl⟩ := L.mkQ_surjective q
    obtain ⟨a, ha⟩ := L.exists_coact_eq_tmul_add_tmul_of_coact_mkQ_eq_tmul hL
      (GroupLike.mem_weightSpace.mp hq)
    obtain ⟨c, hc⟩ := exists_coact_sub_smul_eq_tmul_of_skewPrimitive_one_eq_bot hP
      h.isGroupLikeElem_val hvg ha
    refine ⟨w, ?_, rfl⟩
    rw [← sub_add_cancel w (c • v)]
    exact add_mem (Submodule.mem_iSup_of_mem h (GroupLike.mem_weightSpace.mpr hc))
      (Submodule.smul_mem _ c
        (Submodule.mem_iSup_of_mem ⟨g, hg⟩ (GroupLike.mem_weightSpace.mpr hvg)))

end Comodule

/-- **A cocommutative Hopf algebra over an algebraically closed field without nonzero primitive
elements is spanned by its group-like elements.** For the coordinate Hopf algebra of an affine
group: a commutative group without nonzero additive characters is diagonalizable. -/
theorem Subcoalgebra.groupLikeSetSpan_eq_top_of_skewPrimitive_one_eq_bot [IsAlgClosed k]
    (hP : Coalgebra.skewPrimitive k (1 : H) 1 = ⊥) :
    Subcoalgebra.groupLikeSetSpan (R := k) (C := H) Set.univ = ⊤ := by
  refine Subcoalgebra.groupLikeSetSpan_eq_top_of_forall_finite_subcomodule fun N hN ↦ ?_
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  have _ : Module.Finite k N := hN
  exact Comodule.iSup_groupLikeWeightSpace_eq_top_of_finrank_eq hP _ N rfl

/-- **A comodule over a cocommutative Hopf algebra without nonzero primitive elements is the sum
of its weight spaces**, when the base field is algebraically closed. The comodule need not be
finite-dimensional. For the coordinate Hopf algebra of an affine group: every representation of
a commutative group without nonzero additive characters is a sum of characters. -/
theorem Comodule.iSup_groupLikeWeightSpace_eq_top_of_skewPrimitive_one_eq_bot [IsAlgClosed k]
    (hP : Coalgebra.skewPrimitive k (1 : H) 1 = ⊥) :
    ⨆ g : GroupLike k H, g.weightSpace (M := M) = ⊤ :=
  Comodule.iSup_groupLikeWeightSpace_eq_top
    (Subcoalgebra.groupLikeSetSpan_eq_top_of_skewPrimitive_one_eq_bot hP)

end HopfAlgebra

/-- **Over an algebraically closed field, a Hopf algebra is spanned by its group-like elements
exactly when it is cocommutative and has no nonzero primitive element.** For the coordinate Hopf
algebra of an affine group: the group is diagonalizable exactly when it is commutative and has no
nonzero additive character. -/
theorem Subcoalgebra.groupLikeSetSpan_eq_top_iff_isCocomm_and_skewPrimitive_one_eq_bot
    [IsAlgClosed k] {H : Type v} [Ring H] [HopfAlgebra k H] :
    Subcoalgebra.groupLikeSetSpan (R := k) (C := H) Set.univ = ⊤ ↔
      Coalgebra.IsCocomm k H ∧ Coalgebra.skewPrimitive k (1 : H) 1 = ⊥ := by
  refine ⟨fun h ↦ ⟨Subcoalgebra.isCocomm_of_groupLikeSetSpan_eq_top h,
    (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_⟩, fun ⟨hc, hP⟩ ↦ ?_⟩
  · have ha' := (Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul (R := k)).mp
      (Coalgebra.mem_skewPrimitive.mp ha)
    exact Subcoalgebra.eq_zero_of_groupLikeSetSpan_eq_top_of_comul_eq_tmul_add_tmul h
      (g := (1 : H)) Bialgebra.comul_one (by rw [ha', add_comm])
  · let _ := hc
    exact Subcoalgebra.groupLikeSetSpan_eq_top_of_skewPrimitive_one_eq_bot hP

end TauCeti
