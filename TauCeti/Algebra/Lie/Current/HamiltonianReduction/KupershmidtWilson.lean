/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Miura
public import TauCeti.Algebra.Lie.Killing.InvariantForm
public import TauCeti.Algebra.Lie.Oper.ScalarOperator
import Mathlib.Algebra.CharZero.Infinite

/-!
# The Kupershmidt–Wilson theorem

Let `H` be the diagonal Cartan subalgebra of `𝔤 = sl (Fin (m + 1)) K` over a field `K` of
characteristic zero, let `(2ρ^∨, e, f)` be the principal `sl₂` triple for which `f` has ones on the
subdiagonal, and let `κ` be a nondegenerate invariant form on `𝔤`, which is then symmetric
(`LinearMap.BilinForm.lieInvariant.isSymm_of_isKilling`).

An oper `d + (f + ∑ j, q_j p_j) dt`, for a basis `p` of `ker (ad e)`, is the same as a scalar
differential operator `L = ∂^(m+1) + l_(m-1) ∂^(m-1) + ⋯ + l₀` whose coefficients are Laurent series
(`IsSl2Triple.slScalarOperatorEquiv`). This file rewrites the theorem that the Miura transformation
is Poisson (`TauCeti.CurrentAlgebra.isPoissonHom_miuraHom`) in terms of these operators.

* Functions of the coefficients of `L` are functions on opers, by an isomorphism of topological
  algebras (`TauCeti.CurrentAlgebra.scalarOperatorEquiv`). We transport the Drinfeld–Sokolov bracket
  to them (`TauCeti.CurrentAlgebra.scalarOperatorPoisson`).
* Multiplying out `(∂ + u₀) (∂ + u₁) ⋯ (∂ + uₘ)`, for the diagonal entries `u₀, …, uₘ` of
  `A ∈ H((t))`, gives a homomorphism from the functions of the coefficients of `L` to the functions
  on the connections `d + A dt` (`TauCeti.CurrentAlgebra.kupershmidtWilsonHom`).

By the Kupershmidt–Wilson factorization the second homomorphism corresponds to the Miura
homomorphism (`TauCeti.CurrentAlgebra.miuraHom_scalarOperatorEquiv`). Hence it is Poisson for the
Heisenberg bracket of the restriction of `κ` to `H`
(`TauCeti.CurrentAlgebra.isPoissonHom_kupershmidtWilsonHom`). In the theorem of Kupershmidt and
Wilson the bracket on the operators is given by the formula of Adler, Gelfand and Dickey. Here it is
defined as the transport of the Drinfeld–Sokolov bracket, and the comparison with that formula is
not part of this file.

## Main definitions

* `TauCeti.CurrentAlgebra.scalarOperatorEquiv`: functions of the coefficients of scalar operators as
  functions on opers.
* `TauCeti.CurrentAlgebra.kupershmidtWilsonHom`: the pullback of functions along
  `A ↦ (∂ + u₀) (∂ + u₁) ⋯ (∂ + uₘ)`.
* `TauCeti.CurrentAlgebra.scalarOperatorPoisson`: the Drinfeld–Sokolov bracket on the functions of
  the coefficients of scalar operators.

## Main results

* `TauCeti.CurrentAlgebra.eval_scalarOperatorEquiv` and
  `TauCeti.CurrentAlgebra.evalConnection_kupershmidtWilsonHom`: the values of the images of a
  function under these homomorphisms.
* `TauCeti.CurrentAlgebra.miuraHom_scalarOperatorEquiv`: the comparison with the Miura homomorphism.
* `TauCeti.CurrentAlgebra.isPoissonHom_kupershmidtWilsonHom`: the Kupershmidt–Wilson theorem.

## References

* B. A. Kupershmidt and G. Wilson, *Modifying Lax equations and the second Hamiltonian structure*,
  Invent. Math. **62** (1981), 403–436.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

noncomputable section

open Module
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling
  _root_.LieAlgebra.SpecialLinear

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {m : ℕ} {ι μ ν K S : Type*}

/-! ### Functions on scalar operators and functions on opers -/

section ScalarOperator

variable [Field K] [CharZero K] [CommRing S] [Algebra K S] {e f : sl (Fin (m + 1)) K}
  (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan m K)).flip
    (specialLinearPositiveBase m K).flip : specialLinearDiagonalCartan m K) :
      sl (Fin (m + 1)) K) e f) (hf : f.val.IsUnitUpperHessenberg)
  [Fintype ν] (p : Basis ν K (ad K (sl (Fin (m + 1)) K) e).ker)

/-- The pullback of functions of the coefficients of scalar operators to functions on opers. -/
private def scalarOperatorPullback :
    LaurentCoordinateAlgebra (Fin m) K →ₐ[K] LaurentCoordinateAlgebra ν K :=
  pullback (fun N ↦ t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K _) p
      (genericTuple ν K N)) (fun _ ↦ exists_isPoleBound _) fun N i ↦ by
    rw [← HahnSeries.mapAlgHom_apply, ← congrFun (t.slScalarOperatorEquiv_map hf p _
      (relativeLaurentSeriesDerivation_mapAlgHom _) _) i]
    simp only [HahnSeries.mapAlgHom_apply, map_stageRestrict_genericTuple]

private theorem eval_scalarOperatorPullback (q : ν → S⸨X⸩)
    (u : LaurentCoordinateAlgebra (Fin m) K) :
    eval q (exists_isPoleBound q) (scalarOperatorPullback t hf p u) =
      eval (t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K S) p q)
        (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := exists_isPoleBound q
  rw [scalarOperatorPullback, eval_pullback _ _ _ _ hN]
  simp only [← HahnSeries.mapAlgHom_apply, ← congrFun (t.slScalarOperatorEquiv_map hf p _
    (relativeLaurentSeriesDerivation_mapAlgHom _) _) _]
  simp only [HahnSeries.mapAlgHom_apply, map_stageEval_genericTuple hN]

/-- The pullback of functions on opers to functions of the coefficients of scalar operators. -/
private def scalarOperatorPullbackInv :
    LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra (Fin m) K :=
  pullback (fun N ↦ (t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K _) p).symm
      (genericTuple (Fin m) K N)) (fun _ ↦ exists_isPoleBound _) fun N i ↦ by
    rw [← HahnSeries.mapAlgHom_apply, ← congrFun (t.slScalarOperatorEquiv_symm_map hf p _
      (relativeLaurentSeriesDerivation_mapAlgHom _) _) i]
    simp only [HahnSeries.mapAlgHom_apply, map_stageRestrict_genericTuple]

private theorem eval_scalarOperatorPullbackInv (l : Fin m → S⸨X⸩)
    (u : LaurentCoordinateAlgebra ν K) :
    eval l (exists_isPoleBound l) (scalarOperatorPullbackInv t hf p u) =
      eval ((t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K S) p).symm l)
        (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := exists_isPoleBound l
  rw [scalarOperatorPullbackInv, eval_pullback _ _ _ _ hN]
  simp only [← HahnSeries.mapAlgHom_apply, ← congrFun (t.slScalarOperatorEquiv_symm_map hf p _
    (relativeLaurentSeriesDerivation_mapAlgHom _) _) _]
  simp only [HahnSeries.mapAlgHom_apply, map_stageEval_genericTuple hN]

/-- **Functions on opers are functions on scalar operators.** The isomorphism of topological
algebras from the functions of `m` Laurent series `l₀, …, l_(m-1)`, regarded as the coefficients of
the scalar operator `∂^(m+1) + ∑ i, l_i ∂^i`, to the functions of the Drinfeld–Sokolov coordinates
`q` of opers for `sl (Fin (m + 1)) K`. It is the pullback of functions along the map from `q` to the
coefficients of the scalar operator of `d + (f + ∑ j, q_j p_j) dt`
(`TauCeti.CurrentAlgebra.eval_scalarOperatorEquiv`). -/
def scalarOperatorEquiv :
    LaurentCoordinateAlgebra (Fin m) K ≃A[K] LaurentCoordinateAlgebra ν K where
  __ := AlgEquiv.ofAlgHom (scalarOperatorPullback t hf p) (scalarOperatorPullbackInv t hf p)
    (AlgHom.ext fun u ↦ ext_of_forall_eval_eq fun q _ ↦ by
      rw [AlgHom.comp_apply, eval_scalarOperatorPullback, eval_scalarOperatorPullbackInv]
      simp only [Equiv.symm_apply_apply, AlgHom.id_apply])
    (AlgHom.ext fun u ↦ ext_of_forall_eval_eq fun l _ ↦ by
      rw [AlgHom.comp_apply, eval_scalarOperatorPullbackInv, eval_scalarOperatorPullback]
      simp only [Equiv.apply_symm_apply, AlgHom.id_apply])
  continuous_toFun := continuous_pullback _ _ _
  continuous_invFun := continuous_pullback _ _ _

/-- The value of the image of `u` at the coordinates `q` of an oper, over any commutative
`K`-algebra, is the value of `u` at the coefficients of the scalar operator of the oper. -/
@[simp]
theorem eval_scalarOperatorEquiv (q : ν → S⸨X⸩) (u : LaurentCoordinateAlgebra (Fin m) K) :
    eval q (exists_isPoleBound q) (scalarOperatorEquiv t hf p u) =
      eval (t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K S) p q)
        (exists_isPoleBound _) u :=
  -- by definition, `scalarOperatorEquiv` applies `scalarOperatorPullback`
  eval_scalarOperatorPullback t hf p q u

/-- The value of the inverse image of `u` at the tuple `l` is the value of `u` at the coordinates of
the oper whose scalar operator has the coefficients `l`. -/
@[simp]
theorem eval_scalarOperatorEquiv_symm (l : Fin m → S⸨X⸩) (u : LaurentCoordinateAlgebra ν K) :
    eval l (exists_isPoleBound l) ((scalarOperatorEquiv t hf p).symm u) =
      eval ((t.slScalarOperatorEquiv hf (relativeLaurentSeriesDerivation K S) p).symm l)
        (exists_isPoleBound _) u :=
  -- by definition, the inverse of `scalarOperatorEquiv` applies `scalarOperatorPullbackInv`
  eval_scalarOperatorPullbackInv t hf p l u

end ScalarOperator

/-! ### The Kupershmidt–Wilson homomorphism -/

section Hom

variable [CommRing K] [CommRing S] [Algebra K S] (a : Basis μ K (specialLinearDiagonalCartan m K))
  {κ : LinearMap.BilinForm K (specialLinearDiagonalCartan m K)} (hκb : Function.Bijective κ)

/-- **The Kupershmidt–Wilson homomorphism**, from the functions of `m` Laurent series
`l₀, …, l_(m-1)` to the functions on the connections `d + A dt` with `A ∈ H((t))`. It is the
pullback of functions along the map from `A`, with diagonal entries `u₀, …, uₘ`, to the coefficients
of `1, ∂, …, ∂^(m-1)` in the operator `(∂ + u₀) (∂ + u₁) ⋯ (∂ + uₘ)`
(`TauCeti.CurrentAlgebra.evalConnection_kupershmidtWilsonHom`). The bijective form `κ` on `H` only
serves to identify functions on connections with the elements of the coordinate algebra. -/
def kupershmidtWilsonHom :
    LaurentCoordinateAlgebra (Fin m) K →ₐ[K] LaurentCoordinateAlgebra μ K :=
  pullback (fun N ↦
      (relativeLaurentSeriesDerivation K _).slProdCoeff (genericConnection a hκb N))
    (fun _ ↦ exists_isPoleBound _) fun N i ↦ by
      rw [← HahnSeries.mapAlgHom_apply, ← Derivation.slProdCoeff_map _
        (relativeLaurentSeriesDerivation_mapAlgHom _),
        map_genericConnection hκb _ (A := genericConnection a hκb N)]
      simp [connectionCoordinates_genericConnection]

/-- The Kupershmidt–Wilson homomorphism is continuous. -/
theorem continuous_kupershmidtWilsonHom : Continuous (kupershmidtWilsonHom a hκb) := by
  rw [kupershmidtWilsonHom]
  exact continuous_pullback _ _ _

/-- **The values of the Kupershmidt–Wilson homomorphism**: the value of the image of `u` at
`d + A dt`, over any commutative `K`-algebra, is the value of `u` at the coefficients of the product
`(∂ + u₀) (∂ + u₁) ⋯ (∂ + uₘ)` for the diagonal entries of `A`. -/
@[simp]
theorem evalConnection_kupershmidtWilsonHom (A : S⸨X⸩ ⊗[K] specialLinearDiagonalCartan m K)
    (u : LaurentCoordinateAlgebra (Fin m) K) :
    evalConnection a κ A (kupershmidtWilsonHom a hκb u) =
      eval ((relativeLaurentSeriesDerivation K S).slProdCoeff A) (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := exists_isPoleBound_connectionCoordinates a κ A
  rw [evalConnection_eq_eval a κ rfl ⟨N, hN⟩, kupershmidtWilsonHom, eval_pullback _ _ _ _ hN]
  simp only [← HahnSeries.mapAlgHom_apply, ← Derivation.slProdCoeff_map _
    (relativeLaurentSeriesDerivation_mapAlgHom _),
    map_genericConnection hκb _ (map_stageEval_genericTuple hN)]

end Hom

/-! ### The Poisson property -/

section Poisson

variable [Field K] [CharZero K] (c : Basis ι K (sl (Fin (m + 1)) K))
  (a : Basis μ K (specialLinearDiagonalCartan m K))
  {κ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)} (hκ : κ.lieInvariant (sl (Fin (m + 1)) K))
  (hκb : Function.Bijective κ) {e f : sl (Fin (m + 1)) K}
  (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan m K)).flip
    (specialLinearPositiveBase m K).flip : specialLinearDiagonalCartan m K) :
      sl (Fin (m + 1)) K) e f) (hf : f.val.IsUnitUpperHessenberg)
  [Fintype ν] (p : Basis ν K (ad K (sl (Fin (m + 1)) K) e).ker)

/-- **The Miura homomorphism in terms of scalar operators** is the Kupershmidt–Wilson
homomorphism. -/
theorem miuraHom_scalarOperatorEquiv (u : LaurentCoordinateAlgebra (Fin m) K) :
    miuraHom c a hκb t p (scalarOperatorEquiv t hf p u) =
      kupershmidtWilsonHom a (hκ.bijective_compl₁₂_incl hκb) u := by
  refine ext_of_forall_evalConnection_eq a (hκ.bijective_compl₁₂_incl hκb) fun A ↦ ?_
  rw [evalConnection_miuraHom c a hκ hκb t p, eval_scalarOperatorEquiv,
    evalConnection_kupershmidtWilsonHom]
  simp only [t.slScalarOperatorEquiv_normalFormCoordinates_one_tmul_f_add_baseChange_incl hf]

/-- **The Drinfeld–Sokolov bracket on functions of scalar operators**: the Poisson bracket on the
functions of the coefficients of scalar operators which corresponds to the bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson` of functions on opers under the isomorphism
`TauCeti.CurrentAlgebra.scalarOperatorEquiv`. -/
def scalarOperatorPoisson : PoissonBracket K (LaurentCoordinateAlgebra (Fin m) K) :=
  PoissonBracket.congr (scalarOperatorEquiv t hf p).toAlgEquiv.symm
    (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p)

/-- The values of the bracket on functions of scalar operators. -/
theorem scalarOperatorPoisson_apply (u v : LaurentCoordinateAlgebra (Fin m) K) :
    scalarOperatorPoisson c hκ hκb t hf p u v =
      (scalarOperatorEquiv t hf p).symm
        (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p
          (scalarOperatorEquiv t hf p u) (scalarOperatorEquiv t hf p v)) := by
  rw [scalarOperatorPoisson, PoissonBracket.congr_apply, AlgEquiv.symm_symm,
    ← ContinuousAlgEquiv.symm_toAlgEquiv, ContinuousAlgEquiv.coe_toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The isomorphism of the functions of scalar operators with the functions on opers is a Poisson
isomorphism. -/
theorem isPoissonHom_scalarOperatorEquiv :
    PoissonBracket.IsPoissonHom (scalarOperatorPoisson c hκ hκb t hf p)
      (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p)
      (scalarOperatorEquiv t hf p).toAlgEquiv := by
  simpa only [scalarOperatorPoisson, AlgEquiv.symm_symm] using
    (PoissonBracket.isPoissonHom_congr (scalarOperatorEquiv t hf p).toAlgEquiv.symm _).symm

/-- **The Kupershmidt–Wilson theorem**: multiplying out the product
`(∂ + u₀) (∂ + u₁) ⋯ (∂ + uₘ)` is a Poisson map. The homomorphism
`TauCeti.CurrentAlgebra.kupershmidtWilsonHom` is a Poisson homomorphism from the functions of the
coefficients of scalar operators, with the transported Drinfeld–Sokolov bracket
`TauCeti.CurrentAlgebra.scalarOperatorPoisson`, to the functions on the connections for the diagonal
Cartan subalgebra `H`, with the Heisenberg bracket of the restriction of `κ` to `H`. -/
theorem isPoissonHom_kupershmidtWilsonHom :
    PoissonBracket.IsPoissonHom (scalarOperatorPoisson c hκ hκb t hf p)
      (affinePoisson a (hκ.compl₁₂ (specialLinearDiagonalCartan m K).incl)
        (hκ.isSymm_of_isKilling.compl₁₂ (specialLinearDiagonalCartan m K).incl.toLinearMap))
      (kupershmidtWilsonHom a (hκ.bijective_compl₁₂_incl hκb)) := by
  have h : kupershmidtWilsonHom a (hκ.bijective_compl₁₂_incl hκb) =
      (miuraHom c a hκb t p).comp (scalarOperatorEquiv t hf p).toAlgEquiv :=
    AlgHom.ext fun u ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv,
        miuraHom_scalarOperatorEquiv c a hκ hκb t hf p]
  rw [h]
  exact (isPoissonHom_miuraHom c a hκ hκ.isSymm_of_isKilling hκb t p).comp
    (isPoissonHom_scalarOperatorEquiv c hκ hκb t hf p)

end Poisson

end TauCeti.CurrentAlgebra
