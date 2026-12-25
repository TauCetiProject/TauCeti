/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
public import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel

/-!
# Borel subgroups under an extension of algebraically closed fields: checks

Two checks of `TauCeti.HopfIdeal.IsBorelOverAlgClosed.baseChange`, for algebraically closed
fields `k ⊆ K`.

* For a torus `T`, the whole group is the Borel subgroup, over `k` and over `K`: the zero Hopf
  ideal is a Borel subgroup of `T` and of `T_K`.
* For `GL_n`, the base change of the upper-triangular subgroup over `k` is a Borel subgroup of
  `GL_{n, K}`, and the base-change isomorphism `K ⊗[k] k[GL_n] ≅ K[GL_n]` carries it to the
  upper-triangular subgroup over `K`. So the theorem recovers the upper-triangular Borel subgroup
  of `GL_{n, K}` from the one over `k`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]

/-- For a torus, the whole group is the Borel subgroup over `k` and, after base change, over
`K`. -/
example (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥)) :
    HopfIdeal.IsBorelOverAlgClosed k H ⊥ ∧
      HopfIdeal.IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) ⊥ := by
  have h : HopfIdeal.IsBorelOverAlgClosed k H ⊥ :=
    (HopfIdeal.isBorelOverAlgClosed_iff k H ⊥).mpr
      ⟨inferInstance, HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hH,
        fun _ _ _ ↦ bot_le⟩
  exact ⟨h, CommHopfAlgCat.baseChangeHopfIdeal_bot (K := K) (H := H.obj) ▸ h.baseChange⟩

/-- The upper-triangular Borel subgroup of `GL_{n, K}` is the base change of the one over `k`, so
it is a Borel subgroup by `TauCeti.HopfIdeal.IsBorelOverAlgClosed.baseChange`. -/
example (n : ℕ) :
    HopfIdeal.IsBorelOverAlgClosed K
      (FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n))
      (GeneralLinear.UpperTriangular.definingHopfIdeal K n) := by
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)) ≅
      FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n) :=
    ObjectProperty.isoMk _ (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n)
  have h :=
    (GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k n).baseChange (K := K)
  have hJ : (CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (GeneralLinear.UpperTriangular.definingHopfIdeal k n)).comapOfSurjective
      (FiniteTypeCommHopfAlgCat.toBialgHom e.symm.hom)
      (ConcreteCategory.bijective_of_isIso e.symm.hom).2 =
        GeneralLinear.UpperTriangular.definingHopfIdeal K n :=
    (CommHopfAlgCat.comapOfSurjective_inv_eq_map_hom
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n) _).trans
      (GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal k K)
  exact hJ ▸ h.comapOfIso e.symm

end TauCeti
