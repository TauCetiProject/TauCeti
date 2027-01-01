/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Ultraproducts

/-!
# The diagonal embedding into an ultrapower and change of index

An `L`-structure `M` embeds into its ultrapower `(U : Filter ι).Product fun _ => M` by sending
`x` to the class of the constant family at `x`. The embedding is elementary by Łoś's theorem
when `M` is nonempty, and by an isomorphism preserving nullary relations when `M` is empty.
Along a principal ultrafilter it is onto, so that ultrapower is isomorphic to `M`.

In nonstandard analysis this embedding is the star map `x ↦ *x` from a structure into its
nonstandard extension.

A map `h : ι → κ` of index types embeds the ultrapower of `M` by the image of `U` under `h`
elementarily into the ultrapower by `U`, by composition of representatives with `h`. This embedding
commutes with the diagonal embeddings.

## Main declarations

* `FirstOrder.Language.Ultraproduct.diagonal`: the diagonal elementary embedding.
* `FirstOrder.Language.Ultraproduct.diagonal_pure_surjective`: it is onto along a principal
  ultrafilter.
* `FirstOrder.Language.Ultraproduct.diagonalEquivPure`: the ultrapower along a principal
  ultrafilter is isomorphic to `M`.
* `FirstOrder.Language.Ultraproduct.mapEmbedding`: the elementary embedding of the ultrapower by an
  image of `U` into the ultrapower by `U`.
-/

public section

open Filter

namespace FirstOrder.Language.Ultraproduct

variable (L : Language) {ι : Type*} (U : Ultrafilter ι) (M : Type*) [L.Structure M]

/-- The diagonal embedding of a structure into its ultrapower, sending `x` to the class of the
constant family at `x`. For nonempty structures it is elementary by Łoś's theorem; for empty
structures it is an isomorphism, including preservation of nullary relations. -/
noncomputable def diagonal : M ↪ₑ[L] (U : Filter ι).Product fun _ : ι => M where
  toFun x := ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M)
  map_formula' n φ v := by
    classical
    cases isEmpty_or_nonempty M with
    | inr h =>
      exact (realize_formula_cast φ fun j (_ : ι) => v j).trans eventually_const
    | inl h =>
      have : Nonempty ι := Filter.nonempty_of_neBot (U : Filter ι)
      -- `Filter.Product` is defined as a quotient, which is empty when the carrier is.
      have : IsEmpty ((U : Filter ι).Product fun _ : ι => M) :=
        inferInstanceAs (IsEmpty (Quotient ((U : Filter ι).productSetoid fun _ : ι => M)))
      let e : M ≃[L] (U : Filter ι).Product fun _ : ι => M :=
        { toEquiv := Equiv.ofBijective
            (fun x => ((fun _ => x : ι → M) : (U : Filter ι).Product fun _ : ι => M))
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
  induction y using Quotient.inductionOn with
  | _ f => exact ⟨f j, Quotient.sound (Ultrafilter.mem_pure.mpr rfl)⟩

variable (L M) in
/-- The ultrapower of `M` along a principal ultrafilter is isomorphic to `M`, by the diagonal
embedding. -/
noncomputable def diagonalEquivPure (j : ι) :
    M ≃[L] ((pure j : Ultrafilter ι) : Filter ι).Product fun _ : ι => M :=
  let f := (diagonal L (pure j) M).toEmbedding
  ⟨f.toEmbedding.equivOfSurjective (diagonal_pure_surjective (L := L) (M := M) j),
    f.map_fun', f.map_rel'⟩

/-- The isomorphism with the principal ultrapower is the diagonal embedding.
The simp rule fires before simplification rewrites the coercion of the principal ultrafilter. -/
@[simp↓]
theorem diagonalEquivPure_apply (j : ι) (x : M) :
    diagonalEquivPure L M j x = diagonal L (pure j) M x := (rfl)

/-- The inverse of the principal ultrapower isomorphism evaluates a representative at `j`.
The simp rule fires before simplification rewrites the coercion of the principal ultrafilter. -/
@[simp↓]
theorem diagonalEquivPure_symm_apply (j : ι) (f : ι → M) :
    (diagonalEquivPure L M j).symm
      (f : ((pure j : Ultrafilter ι) : Filter ι).Product fun _ => M) = f j :=
  (diagonalEquivPure L M j).toEquiv.symm_apply_eq.mpr
    (Quotient.sound (Ultrafilter.mem_pure.mpr rfl))

section Map

variable {κ : Type*} (h : ι → κ)

variable (L U M) in
/-- The elementary embedding of the ultrapower of `M` by the image of `U` under `h : ι → κ` into the
ultrapower by `U`, sending the class of `f : κ → M` to the class of `f ∘ h`. It is the composition
of germs `Filter.Germ.compTendsto` with `h`. -/
noncomputable def mapEmbedding :
    (U.map h : Filter κ).Product (fun _ : κ => M) ↪ₑ[L] (U : Filter ι).Product fun _ : ι => M where
  -- For a constant family, `Filter.Product` is definitionally `Filter.Germ`.
  toFun x := Germ.compTendsto (l := (U.map h : Filter κ)) (β := M) x h tendsto_map
  map_formula' n φ v := by
    cases isEmpty_or_nonempty M with
    | inr hM =>
      induction v using Quotient.induction_on_pi with
      | _ f =>
        exact (realize_formula_cast φ fun j => f j ∘ h).trans
          (realize_formula_cast (u := U.map h) φ f).symm
    | inl hM =>
      -- The ultrapower is empty, so its elements are diagonal and both sides are truth in `M`.
      have : Nonempty κ := Filter.nonempty_of_neBot (U.map h : Filter κ)
      have : IsEmpty ((U.map h : Filter κ).Product fun _ : κ => M) :=
        inferInstanceAs (IsEmpty (Quotient ((U.map h : Filter κ).productSetoid fun _ : κ => M)))
      let w (j : Fin n) : M := isEmptyElim (v j)
      have hw := (diagonal L U M).map_formula φ w
      have hw' := (diagonal L (U.map h) M).map_formula φ w
      convert hw.trans hw'.symm using 2
      exact funext fun j => isEmptyElim (v j)

/-- The embedding `mapEmbedding` sends the class of `f` to the class of `f ∘ h`.
The simp rule fires before simplification rewrites the coercion of the image ultrafilter. -/
@[simp↓]
theorem mapEmbedding_coe (f : κ → M) :
    mapEmbedding L U M h (f : (U.map h : Filter κ).Product fun _ : κ => M) =
      ((f ∘ h : ι → M) : (U : Filter ι).Product fun _ : ι => M) :=
  Germ.coe_compTendsto f tendsto_map

/-- The change of index commutes with the diagonal embeddings. -/
@[simp]
theorem mapEmbedding_comp_diagonal :
    (mapEmbedding L U M h).comp (diagonal L (U.map h) M) = diagonal L U M :=
  ElementaryEmbedding.ext fun x => by
    rw [ElementaryEmbedding.comp_apply, diagonal_apply, diagonal_apply]
    exact mapEmbedding_coe h _

end Map

end FirstOrder.Language.Ultraproduct
