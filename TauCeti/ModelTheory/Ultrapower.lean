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
* `FirstOrder.Language.Ultraproduct.diagonal_surjective_pure`: it is onto along a principal
  ultrafilter.
* `FirstOrder.Language.Ultraproduct.diagonalEquivPure`: the ultrapower along a principal
  ultrafilter is isomorphic to `M`.
-/

public section

open Filter

namespace FirstOrder.Language.Ultraproduct

variable (L : Language) {ι : Type*} (U : Ultrafilter ι) (M : Type*) [L.Structure M]

/-- The diagonal embedding of a structure into its ultrapower, sending `x` to the class of the
constant family at `x`. For nonempty structures it is elementary by Łoś's theorem; for empty
structures it is an isomorphism, including preservation of nullary relations. -/
@[expose] noncomputable def diagonal : M ↪ₑ[L] (U : Filter ι).Product fun _ : ι => M where
  toFun x := ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M)
  map_formula' n φ v := by
    classical
    cases isEmpty_or_nonempty M with
    | inr h =>
      exact (realize_formula_cast φ fun j (_ : ι) => v j).trans eventually_const
    | inl h =>
      have : Nonempty ι := Filter.nonempty_of_neBot (U : Filter ι)
      have : IsEmpty ((U : Filter ι).Product fun _ : ι => M) :=
        ⟨fun z => Quotient.inductionOn z fun f => isEmptyElim (f (Classical.choice ‹Nonempty ι›))⟩
      let e : M ≃[L] (U : Filter ι).Product fun _ : ι => M :=
        { toEquiv := Equiv.ofBijective
            (fun x => ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M))
            ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
          map_fun' f x := isEmptyElim (Structure.funMap f x)
          map_rel' r x := by
            exact (relMap_quotient_mk' _ r (fun i (_ : ι) => x i)).trans eventually_const }
      exact e.toElementaryEmbedding.map_formula' φ v

variable {L U M}

@[simp]
theorem diagonal_apply (x : M) :
    diagonal L U M x = ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M) :=
  rfl

/-- Along a principal ultrafilter `pure j`, every element of the ultrapower is diagonal: it is
the class of the constant family at its value at `j`. -/
theorem diagonal_surjective_pure (j : ι) : Function.Surjective (diagonal L (pure j) M) := by
  rintro ⟨f⟩
  exact ⟨f j, Quotient.sound
    (show ∀ᶠ i in ((pure j : Ultrafilter ι) : Filter ι), f j = f i from rfl)⟩

variable (L M) in
/-- The ultrapower of `M` along a principal ultrafilter is isomorphic to `M`, by the diagonal
embedding. -/
@[expose] noncomputable def diagonalEquivPure (j : ι) :
    M ≃[L] ((pure j : Ultrafilter ι) : Filter ι).Product fun _ : ι => M :=
  ⟨Equiv.ofBijective (diagonal L (pure j) M) ⟨(diagonal L (pure j) M).injective,
    diagonal_surjective_pure j⟩, (diagonal L (pure j) M).toEmbedding.map_fun',
    (diagonal L (pure j) M).toEmbedding.map_rel'⟩

/-- The isomorphism with the principal ultrapower is the diagonal embedding. This is not a `simp`
lemma: `simp` rewrites the coercion of `pure j` in its type, so its left-hand side is not in
`simp` normal form. -/
theorem diagonalEquivPure_apply (j : ι) (x : M) :
    diagonalEquivPure L M j x = diagonal L (pure j) M x :=
  rfl

end FirstOrder.Language.Ultraproduct
