/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Even Clifford algebras along a change of base ring

Let `R → S` be an algebra, `Q` a quadratic form over `R` on `M` and `Q'` a quadratic form over
`S` on `N`, where `N` is also an `R`-module through `S`. An `R`-linear map `f : M → N` with
`Q' (f m) = Q m` in `S` induces an `R`-algebra map `ι m₁ ι m₂ ↦ ι (f m₁) ι (f m₂)` between the even
Clifford algebras. No hypothesis on `2` is needed, unlike for Mathlib's
`CliffordAlgebra.ofBaseChange`, and `N` need not be the tensor product `S ⊗[R] M`.

When `N = S ⊗[R] M` and `Q' (1 ⊗ m) = Q m`, the induced `S`-algebra map
`S ⊗[R] CliffordAlgebra.even Q → CliffordAlgebra.even Q'` is an isomorphism: the even Clifford
algebra commutes with base change, again with no hypothesis on `2` and none on `M`. The inverse
sends `ι x ι y` to the base change of `(m₁, m₂) ↦ ι m₁ ι m₂` at `(x, y)`; the relations of the
even Clifford algebra of `Q'` hold for it because both sides of each are quadratic in one variable
and agree on the elements `1 ⊗ m` (`baseChange_ext`). Such a `Q'` is unique by the same lemma; for
a free `M` it is `QuadraticForm.freeBaseChange`, and when `2` is invertible it is Mathlib's
`QuadraticForm.baseChange`, for which `CliffordAlgebra.equivBaseChange` is the corresponding
isomorphism of whole Clifford algebras.

## Main definitions

* `TauCeti.evenBaseChange`: the map `CliffordAlgebra.even Q →ₐ[R] CliffordAlgebra.even Q'`
  induced by such an `f`.
* `TauCeti.evenBaseChangeEquiv`: the `S`-algebra isomorphism
  `S ⊗[R] CliffordAlgebra.even Q ≃ₐ[S] CliffordAlgebra.even Q'` when `Q' (1 ⊗ m) = Q m`.

## Main results

* `TauCeti.evenBaseChange_ι`: the map sends `ι m₁ ι m₂` to `ι (f m₁) ι (f m₂)`.
* `TauCeti.evenBaseChangeEquiv_tmul`: the isomorphism sends `s ⊗ x` to `s • evenBaseChange x`,
  for `TauCeti.evenBaseChange` of `m ↦ 1 ⊗ m`; `TauCeti.evenBaseChangeEquiv_one_tmul` and
  `TauCeti.evenBaseChangeEquiv_tmul_ι` are its values on `1 ⊗ x` and on generators, and
  `TauCeti.evenBaseChangeEquiv_symm_ι` gives the inverse on generators.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, proof of Proposition C.2.2 (p. 309), which
  computes `C(V, q)` and `C₀(V, q)` after a base change that splits `q`.
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra

section Map

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {Q : QuadraticForm R M} {Q' : QuadraticForm S N}

/-- The bilinear map `(m₁, m₂) ↦ ι (f m₁) ι (f m₂)`. -/
private noncomputable def evenBaseChangeHom (f : M →ₗ[R] N)
    (hf : ∀ m, Q' (f m) = algebraMap R S (Q m)) : EvenHom Q (even Q') where
  bilin := LinearMap.mk₂ R (fun m₁ m₂ ↦ (even.ι Q').bilin (f m₁) (f m₂))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c _ _ ↦ by
      simp only [map_smul, ← algebraMap_smul S c, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun c _ _ ↦ by simp only [map_smul, ← algebraMap_smul S c])
  contract m := by
    rw [LinearMap.mk₂_apply, (even.ι _).contract, hf, ← IsScalarTower.algebraMap_apply]
  contract_mid m₁ m₂ m₃ := by
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, LinearMap.mk₂_apply,
      (even.ι _).contract_mid, hf, algebraMap_smul]

/-- The `R`-algebra map `CliffordAlgebra.even Q → CliffordAlgebra.even Q'` induced by an
`R`-linear map `f : M → N` into an `S`-module with `Q' (f m) = algebraMap R S (Q m)`, sending
`ι m₁ ι m₂` to `ι (f m₁) ι (f m₂)`. -/
noncomputable def evenBaseChange (f : M →ₗ[R] N) (hf : ∀ m, Q' (f m) = algebraMap R S (Q m)) :
    even Q →ₐ[R] even Q' :=
  even.lift Q (evenBaseChangeHom f hf)

/-- The map `evenBaseChange f hf` sends `ι m₁ ι m₂` to `ι (f m₁) ι (f m₂)`. -/
@[simp]
theorem evenBaseChange_ι (f : M →ₗ[R] N) (hf : ∀ m, Q' (f m) = algebraMap R S (Q m))
    (m₁ m₂ : M) :
    evenBaseChange f hf ((even.ι Q).bilin m₁ m₂) = (even.ι Q').bilin (f m₁) (f m₂) := by
  simp [evenBaseChange, evenBaseChangeHom]

end Map

section TensorProduct

open TensorProduct

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {Q' : QuadraticForm S (S ⊗[R] M)}

/-- The base change of `(m₁, m₂) ↦ ι m₁ ι m₂` to `S ⊗[R] M` satisfies the relations of the even
Clifford algebra of `Q'`. -/
private noncomputable def evenOfBaseChangeHom
    (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) : EvenHom Q' (S ⊗[R] even Q) where
  bilin := LinearMap.BilinMap.baseChange S (even.ι Q).bilin
  contract x := by
    -- Both sides are quadratic in `x`, and they agree on the elements `1 ⊗ m`.
    have h : LinearMap.BilinMap.toQuadraticMap
        (LinearMap.BilinMap.baseChange S (even.ι Q).bilin) =
        (Algebra.linearMap S (S ⊗[R] even Q)).compQuadraticMap Q' := by
      refine baseChange_ext fun m ↦ ?_
      simp [(even.ι Q).contract, hQ', Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact DFunLike.congr_fun h x
  contract_mid x y z := by
    -- For fixed `x` and `z`, both sides are quadratic in `y`; they agree on the `1 ⊗ m`.
    have h : LinearMap.BilinMap.toQuadraticMap ((LinearMap.mul S (S ⊗[R] even Q)).compl₁₂
        (LinearMap.BilinMap.baseChange S (even.ι Q).bilin x)
        ((LinearMap.BilinMap.baseChange S (even.ι Q).bilin).flip z)) =
        (LinearMap.toSpanSingleton S _
          (LinearMap.BilinMap.baseChange S (even.ι Q).bilin x z)).compQuadraticMap Q' := by
      refine baseChange_ext fun m ↦ ?_
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.compQuadraticMap_apply,
        LinearMap.toSpanSingleton_apply, hQ']
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx', smul_add]
      | tmul a n =>
        induction z using TensorProduct.inductionOn with
        | add z z' hz hz' => simp only [map_add, mul_add, hz, hz', smul_add]
        | tmul b k => simp [(even.ι Q).contract_mid, tmul_smul, algebraMap_smul]
    exact DFunLike.congr_fun h y

/- The base-change statements below pass `by simpa using hQ'`, rather than `hQ'` itself, as the
hypothesis of `TauCeti.evenBaseChange` at `TensorProduct.mk R S M 1`: that hypothesis mentions
`TensorProduct.mk R S M 1 m`, which is `1 ⊗ m` only after unfolding `TensorProduct.mk`, and with
`hQ'` itself the terms would not be type-correct at the transparency `simp` and `rw` work at, so
that `TauCeti.evenBaseChange_ι` could not rewrite them. -/

/-- The `S`-algebra map `S ⊗[R] CliffordAlgebra.even Q → CliffordAlgebra.even Q'` induced by
`m ↦ 1 ⊗ m`. -/
private noncomputable def evenToBaseChange (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) :
    S ⊗[R] even Q →ₐ[S] even Q' :=
  Algebra.TensorProduct.lift (Algebra.ofId S (even Q'))
    (evenBaseChange (Q' := Q') (TensorProduct.mk R S M 1) (by simpa using hQ'))
    fun _ _ ↦ Algebra.commutes _ _

private theorem evenToBaseChange_tmul (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) (s : S)
    (x : even Q) :
    evenToBaseChange hQ' (s ⊗ₜ x) =
      s • evenBaseChange (Q' := Q') (TensorProduct.mk R S M 1) (by simpa using hQ') x := by
  rw [Algebra.smul_def, ← Algebra.ofId_apply]
  -- `rw [Algebra.TensorProduct.lift_tmul]` does not apply: that lemma is stated with the additive
  -- structure of `CliffordAlgebra.even Q` coming from its ring structure, while the tensor
  -- product here is formed with the one it has as a subalgebra, and the two agree only after
  -- unfolding.
  exact Algebra.TensorProduct.lift_tmul _ _ _ s x

variable (Q') in
/-- **The even Clifford algebra commutes with base change.** If `Q'` is a quadratic form over `S`
on `S ⊗[R] M` with `Q' (1 ⊗ m) = Q m`, the `S`-algebra map
`S ⊗[R] CliffordAlgebra.even Q → CliffordAlgebra.even Q'` induced by `m ↦ 1 ⊗ m` is an
isomorphism. Nothing is assumed of `2` or of `M`. -/
noncomputable def evenBaseChangeEquiv (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) :
    S ⊗[R] even Q ≃ₐ[S] even Q' :=
  AlgEquiv.ofAlgHom (evenToBaseChange hQ') (even.lift Q' (evenOfBaseChangeHom hQ'))
    (by
      ext x y
      simp [evenToBaseChange_tmul, evenOfBaseChangeHom])
    (by
      ext x y
      simp [evenToBaseChange_tmul, evenOfBaseChangeHom])

/-- The isomorphism `S ⊗[R] CliffordAlgebra.even Q ≃ CliffordAlgebra.even Q'` sends `s ⊗ x` to
`s • evenBaseChange x`, for the map `TauCeti.evenBaseChange` induced by `m ↦ 1 ⊗ m`. -/
@[simp]
theorem evenBaseChangeEquiv_tmul (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) (s : S)
    (x : even Q) :
    evenBaseChangeEquiv Q' hQ' (s ⊗ₜ x) =
      s • evenBaseChange (Q' := Q') (TensorProduct.mk R S M 1) (by simpa using hQ') x := by
  rw [evenBaseChangeEquiv, AlgEquiv.ofAlgHom_apply, evenToBaseChange_tmul]

/-- On `1 ⊗ x`, the isomorphism `S ⊗[R] CliffordAlgebra.even Q ≃ CliffordAlgebra.even Q'` is the
map `TauCeti.evenBaseChange` induced by `m ↦ 1 ⊗ m`. -/
theorem evenBaseChangeEquiv_one_tmul (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m))
    (x : even Q) :
    evenBaseChangeEquiv Q' hQ' (1 ⊗ₜ x) =
      evenBaseChange (Q' := Q') (TensorProduct.mk R S M 1) (by simpa using hQ') x := by
  rw [evenBaseChangeEquiv_tmul, one_smul]

/-- The isomorphism `S ⊗[R] CliffordAlgebra.even Q ≃ CliffordAlgebra.even Q'` sends
`s ⊗ ι m₁ ι m₂` to `s • ι (1 ⊗ m₁) ι (1 ⊗ m₂)`. -/
theorem evenBaseChangeEquiv_tmul_ι (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m)) (s : S)
    (m₁ m₂ : M) :
    evenBaseChangeEquiv Q' hQ' (s ⊗ₜ (even.ι Q).bilin m₁ m₂) =
      s • (even.ι Q').bilin (1 ⊗ₜ m₁) (1 ⊗ₜ m₂) := by
  simp

/-- The inverse of `S ⊗[R] CliffordAlgebra.even Q ≃ CliffordAlgebra.even Q'` sends `ι x ι y` to
the base change of `(m₁, m₂) ↦ ι m₁ ι m₂` at `(x, y)`, so `ι (s ⊗ m₁) ι (s' ⊗ m₂)` to
`s s' ⊗ ι m₁ ι m₂`. -/
@[simp]
theorem evenBaseChangeEquiv_symm_ι (hQ' : ∀ m, Q' (1 ⊗ₜ m) = algebraMap R S (Q m))
    (x y : S ⊗[R] M) :
    (evenBaseChangeEquiv Q' hQ').symm ((even.ι Q').bilin x y) =
      LinearMap.BilinMap.baseChange S (even.ι Q).bilin x y := by
  simp [evenBaseChangeEquiv, evenOfBaseChangeHom]

end TensorProduct

end TauCeti
