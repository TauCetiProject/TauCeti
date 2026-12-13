/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Ultraproducts

/-!
# The diagonal embedding into an ultrapower

An `L`-structure `M` embeds into its ultrapower `(U : Filter ι).Product fun _ => M` by sending
`x` to the class of the constant family at `x`. The embedding is elementary by Łoś's theorem
when `M` is nonempty, and by an isomorphism preserving nullary relations when `M` is empty.
Along a principal ultrafilter it is onto, so that ultrapower is isomorphic to `M`.

In nonstandard analysis this embedding is the star map `x ↦ *x` from a structure into its
nonstandard extension.

## Main declarations

* `FirstOrder.Language.Ultraproduct.diagonal`: the diagonal elementary embedding.
* `FirstOrder.Language.Ultraproduct.diagonal_pure_surjective`: it is onto along a principal
  ultrafilter.
* `FirstOrder.Language.Ultraproduct.diagonalEquivPure`: the ultrapower along a principal
  ultrafilter is isomorphic to `M`.
-/

public section

open Filter

/-- Every germ at the pure filter at `j` is the constant germ at the value of its representative
at `j`. -/
theorem Filter.Germ.const_pure_surjective {ι M : Type*} (j : ι) :
    Function.Surjective (Filter.Germ.const : M → Filter.Germ (pure j) M) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ f =>
    exact ⟨f j, Filter.Germ.coe_eq.mpr (Filter.eventually_pure.mpr rfl)⟩

namespace FirstOrder.Language.Ultraproduct

variable (L : Language) {ι : Type*} (U : Ultrafilter ι) (M : Type*) [L.Structure M]

/-- The diagonal embedding of a structure into its ultrapower, sending `x` to the class of the
constant family at `x`. For nonempty structures it is elementary by Łoś's theorem; for empty
structures it is an isomorphism, including preservation of nullary relations. -/
noncomputable def diagonal : M ↪ₑ[L] (U : Filter ι).Product fun _ : ι => M where
  toFun := Filter.Germ.const (l := (U : Filter ι))
  map_formula' n φ v := by
    classical
    cases isEmpty_or_nonempty M with
    | inr h =>
      exact (realize_formula_cast φ fun j (_ : ι) => v j).trans eventually_const
    | inl h =>
      have : Nonempty ι := Filter.nonempty_of_neBot (U : Filter ι)
      have : IsEmpty ((U : Filter ι).Product fun _ : ι => M) := by
        unfold Filter.Product
        infer_instance
      let e : M ≃[L] (U : Filter ι).Product fun _ : ι => M :=
        { toEquiv := Equiv.ofBijective (Filter.Germ.const (l := (U : Filter ι)))
            (Function.Bijective.of_isEmpty _)
          map_fun' f x := isEmptyElim (Structure.funMap f x)
          map_rel' r x := by
            exact (relMap_quotient_mk' ((U : Filter ι).productSetoid fun _ => M) r
              (fun i (_ : ι) => x i)).trans eventually_const }
      exact e.toElementaryEmbedding.map_formula' φ v

variable {L U M}

@[simp]
theorem diagonal_apply (x : M) :
    diagonal L U M x = ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M) := (rfl)

/-- Along a principal ultrafilter `pure j`, every element of the ultrapower is diagonal: it is
the class of the constant family at its value at `j`. -/
theorem diagonal_pure_surjective (j : ι) : Function.Surjective (diagonal L (pure j) M) := by
  intro y
  obtain ⟨x, hx⟩ := Filter.Germ.const_pure_surjective (M := M) j y
  exact ⟨x, (diagonal_apply x).trans hx⟩

variable (L M) in
/-- The ultrapower of `M` along a principal ultrafilter is isomorphic to `M`, by the diagonal
embedding. -/
noncomputable def diagonalEquivPure (j : ι) :
    M ≃[L] ((pure j : Ultrafilter ι) : Filter ι).Product fun _ : ι => M :=
  let f := (diagonal L (pure j) M).toEmbedding
  ⟨f.toEmbedding.equivOfSurjective (diagonal_pure_surjective (L := L) (M := M) j),
    f.map_fun', f.map_rel'⟩

/-- The isomorphism with the principal ultrapower is the diagonal embedding. This is not a `simp`
lemma: `simp` rewrites the coercion of `pure j` in its type, so its left-hand side is not in
`simp` normal form. -/
theorem diagonalEquivPure_apply (j : ι) (x : M) :
    diagonalEquivPure L M j x = diagonal L (pure j) M x := (rfl)

/-- The inverse of the principal ultrapower isomorphism evaluates a representative at `j`.
The simp rule fires before simplification rewrites the coercion of the principal ultrafilter. -/
@[simp↓]
theorem diagonalEquivPure_symm_apply (j : ι) (f : ι → M) :
    (diagonalEquivPure L M j).symm
      (f : ((pure j : Ultrafilter ι) : Filter ι).Product fun _ => M) = f j := by
  apply (diagonalEquivPure L M j).injective
  have h := Equiv.apply_symm_apply (diagonalEquivPure L M j)
    (f : ((pure j : Ultrafilter ι) : Filter ι).Product fun _ => M)
  have h' : (diagonalEquivPure L M j) (f j) =
      (f : ((pure j : Ultrafilter ι) : Filter ι).Product fun _ => M) :=
    (diagonalEquivPure_apply j (f j)).trans <| (diagonal_apply (f j)).trans <|
      Filter.Germ.coe_eq.mpr (Filter.eventually_pure.mpr rfl)
  exact h.trans h'.symm

end FirstOrder.Language.Ultraproduct
