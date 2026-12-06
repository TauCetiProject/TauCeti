/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# The sign twist on the PBW basis and the parabolic sums

The sign twist `TauCeti.TypeAHeckeAlgebra.negEquiv : H_n(q) ≃ H_n(-q)`, `T_i ↦ -T_i`, identifies
the Hecke algebras at the parameters `q` and `-q`. Along a reduced expression it sends the PBW
element `T_w` to `(-1)^ℓ(w) T_w`. Consequently it sends the parabolic weighted sum
`C_J(a) = ∑_(w ∈ W_J) a^ℓ(w) T_w` to `C_J(-a)`. Since the twist negates the eigenvalues `q` and
`-q⁻¹` of the generators into the eigenvalues `-q` and `-(-q)⁻¹` at the parameter `-q`, the
parabolic `q`-symmetrizer at `q` goes to the parabolic `q`-symmetrizer at `-q`, and likewise
for the antisymmetrizers. All of this holds over every commutative ring and at every unit
parameter.

These identities transport constructions built from the PBW basis and the parabolic sums, such
as Murphy's cellular basis, between the parameters `q` and `-q`, in particular between
`q = -1` and the group algebra at `q = 1`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.negEquiv_cast`: the sign twist commutes with transport along an
  equality of strand counts.
* `TauCeti.TypeAHeckeAlgebra.negEquiv_Tw`: the sign twist sends `T_w` to `(-1)^ℓ(w) T_w`.
* `TauCeti.TypeAHeckeAlgebra.negEquiv_parabolicEigenSum`: it sends `C_J(a)` to `C_J(-a)`.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The sign twist commutes with the transport `AlgEquiv.cast` along an equality of strand
counts. -/
theorem negEquiv_cast {m : ℕ} (h : m = n) (x : TypeAHeckeAlgebra R q m) :
    negEquiv R q n (AlgEquiv.cast (R := R) (A := TypeAHeckeAlgebra R q) h x) =
      AlgEquiv.cast (R := R) (A := TypeAHeckeAlgebra R (-q)) h (negEquiv R q m x) := by
  subst h
  rw [AlgEquiv.cast_apply, AlgEquiv.cast_apply, cast_eq, cast_eq]

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

/-- The sign twist sends the PBW element `T_w` at the parameter `q` to `(-1)^ℓ(w) T_w` at the
parameter `-q`. -/
@[simp]
theorem negEquiv_Tw (w : W) :
    negEquiv R q n (Tw q cs w) = ((-1 : R) ^ cs.length w) • Tw (-q) cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hneg : ω.map (fun i ↦ negEquiv R q n (T q i)) = (ω.map (T (-q))).map Neg.neg := by
    simp [List.map_map, Function.comp_def]
  rw [Tw_wordProd cs hω, Tw_wordProd cs hω, map_list_prod, List.map_map, Function.comp_def, hneg,
    List.prod_map_neg, List.length_map, hω, Algebra.smul_def, map_pow, map_neg, map_one]

/-- The sign twist sends the parabolic weighted sum `C_J(a)` at the parameter `q` to the
parabolic weighted sum `C_J(-a)` at the parameter `-q`. -/
@[simp]
theorem negEquiv_parabolicEigenSum (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)] (a : R) :
    negEquiv R q n (parabolicEigenSum (q := q) cs J a) =
      parabolicEigenSum (q := -q) cs J (-a) := by
  let := Fintype.ofFinite (cs.parabolic J)
  rw [parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, negEquiv_Tw, smul_smul, neg_pow a, mul_comm]

end TauCeti.TypeAHeckeAlgebra
