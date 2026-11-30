/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Endomorphisms over a finite field conjugate to multiplication in an extension

Let `L` be a finite extension of a finite field `k`, and let `g` be a `k`-linear endomorphism of a
`k`-vector space `W` of the same dimension as `L`. If `g` is killed by an irreducible polynomial
`P`, then `g` makes `W` a vector space over the field `k[X]/(P)`. Comparing dimensions, the degree
of `P` divides `[L : k]`, so `k[X]/(P)` embeds in `L` and `L` is a vector space over `k[X]/(P)` of
the same dimension as `W`. An isomorphism of these carries multiplication by the image `y` in `L`
of the root of `P` to `g`.

## Main results

* `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`: an endomorphism `g` of `W` killed by an
  irreducible polynomial is conjugate to multiplication by an element of `L`.
* `Module.End.IsSemisimple.exists_conj_lmul_eq`: the same for a semisimple `g` whose characteristic
  polynomial is a power of an irreducible polynomial.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/CuspidalFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.exists_conj_mulLeft_eq`.
-/

public section

open Module Polynomial

namespace Module.End

variable {k L W : Type*} [Field k] [Field L] [Finite L] [Algebra k L] [AddCommGroup W] [Module k W]
  [Module.Finite k W]

/-- Let `L` be a finite extension of the finite field `k`. A `k`-linear endomorphism `g` of a
`k`-vector space `W` with `dim_k W = [L : k]` that is killed by an irreducible polynomial is
conjugate to multiplication by an element of `L`. -/
theorem exists_conj_lmul_eq_of_aeval_eq_zero (hdim : finrank k W = finrank k L) {g : End k W}
    {P : k[X]} (hP : Irreducible P) (h_aeval : aeval g P = 0) :
    ∃ (e : L ≃ₗ[k] W) (y : L), e.conj (Algebra.lmul k L y) = g := by
  have : Fact (Irreducible P) := ⟨hP⟩
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  -- `V` is `W` as a module over `k[X]/(P)` through `g`.
  let V : Type _ := AEval' g
  let e₀ : W ≃ₗ[k] V := AEval'.of g
  have : Module.Finite k V := .equiv e₀
  let : Module (AdjoinRoot P) V := IsTorsionBy.module fun x ↦ LinearMap.congr_fun h_aeval x
  have : IsScalarTower k (AdjoinRoot P) V := IsTorsionBySet.isScalarTower _
  have : Module.Finite (AdjoinRoot P) V := .of_restrictScalars_finite k _ _
  have h_V : finrank k (AdjoinRoot P) * finrank (AdjoinRoot P) V = finrank k L := by
    rw [finrank_mul_finrank k (AdjoinRoot P) V, ← e₀.finrank_eq, hdim]
  -- So the degree of `P` divides that of `L`, and `k[X]/(P)` embeds in `L`.
  let : Algebra (AdjoinRoot P) L :=
    (FiniteField.nonempty_algHom_of_finrank_dvd ⟨_, h_V.symm⟩).some.toAlgebra
  have h_L : finrank k (AdjoinRoot P) * finrank (AdjoinRoot P) L = finrank k L :=
    finrank_mul_finrank k (AdjoinRoot P) L
  -- The two structures have the same dimension; `t` carries `g` to the product with the root.
  let t : V ≃ₗ[AdjoinRoot P] L :=
    LinearEquiv.ofFinrankEq _ _ (mul_left_cancel₀ finrank_pos.ne' (h_V.trans h_L.symm))
  refine ⟨(t.restrictScalars k).symm.trans e₀.symm, algebraMap _ L (AdjoinRoot.root P),
    LinearMap.ext fun w ↦ ?_⟩
  -- `AdjoinRoot.root P` is the class of `X`, which acts on `V` as `g` does on `W`.
  have h_root : AdjoinRoot.root P • e₀ w = e₀ (g w) := AEval'.X_smul_of g w
  simp only [LinearEquiv.conj_apply_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.restrictScalars_apply, ← Algebra.smul_def]
  rw [← t.map_smul, ← LinearEquiv.restrictScalars_apply (R := k) t, LinearEquiv.symm_apply_apply,
    h_root, LinearEquiv.symm_apply_apply]

/-- Let `L` be a finite extension of the finite field `k`. A semisimple `k`-linear endomorphism `g`
of a `k`-vector space `W` with `dim_k W = [L : k]`, whose characteristic polynomial is a power
`P ^ j` of an irreducible `P`, is conjugate to multiplication by an element of `L`. -/
theorem IsSemisimple.exists_conj_lmul_eq (hdim : finrank k W = finrank k L) {g : End k W}
    {P : k[X]} {j : ℕ} (hg : g.IsSemisimple) (hP : Irreducible P)
    (h_charpoly : g.charpoly = P ^ j) :
    ∃ (e : L ≃ₗ[k] W) (y : L), e.conj (Algebra.lmul k L y) = g :=
  -- The minimal polynomial is squarefree and divides `P ^ j`, so `P` kills `g`.
  exists_conj_lmul_eq_of_aeval_eq_zero hdim hP <| minpoly.dvd_iff.mp <|
    hg.minpoly_squarefree.isRadical j P ((LinearMap.minpoly_dvd_charpoly g).trans h_charpoly.dvd)

end Module.End
