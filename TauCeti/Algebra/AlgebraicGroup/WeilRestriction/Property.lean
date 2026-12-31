/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# Properties of affine groups under Weil restriction

Let `L / k` be a finite separable field extension and `G` an affine group of finite type over `L`.
Over an algebraic closure `Ω` of `k` the Weil restriction `Res_{L/k} G` becomes the product of the
conjugates of `G` along the embeddings `τ : L → Ω`
(`TauCeti.CommHopfAlgCat.baseChangeWeilRestrictionIso`). The conjugate of `G` along `τ` is the base
change of `G` along the field extension `τ`. So if a property of affine groups is invariant under
extension of the ground field, and holds for a finite product exactly when it holds for every
factor, then `Res_{L/k} G` has the property if and only if `G` has it.

## Main result

* `TauCeti.FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff`: the criterion for a property of
  affine groups to pass between `G` and `Res_{L/k} G`.

## References

* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **Properties of Weil restrictions.** Let `Q` be a property of affine groups of finite type over
fields that is invariant under extension of the ground field and holds for a finite product exactly
when it holds for every factor. Then, for a finite separable field extension `L / k`, the Weil
restriction `Res_{L/k} G` has the property `Q` if and only if `G` has it. -/
theorem FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff
    (Q : ∀ (F : Type u) [Field F], ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} F))
    [∀ (F : Type u) [Field F], (Q F).IsClosedUnderIsomorphisms]
    (hQ : ∀ (F E : Type u) [Field F] [Field E] [Algebra F E]
      (X : FiniteTypeCommHopfAlgCat.{u, u} F),
      Q E (FiniteTypeCommHopfAlgCat.baseChange (K := E) X) ↔ Q F X)
    (hprod : ∀ (F ι : Type u) [Field F] [Finite ι] (X : ι → FiniteTypeCommHopfAlgCat.{u, u} F),
      Q F (FiniteTypeCommHopfAlgCat.iteratedTensorProduct F X) ↔ ∀ i, Q F (X i))
    (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    Q k (.of k (Algebra.WeilRestriction k L H)) ↔ Q L H := by
  let Ω := AlgebraicClosure k
  have := Algebra.IsFiniteSplit.finite_algHom k Ω L
  let X (τ : L →ₐ[k] Ω) : FiniteTypeCommHopfAlgCat.{u, u} Ω :=
    letI := (τ : L →+* Ω).toAlgebra
    FiniteTypeCommHopfAlgCat.baseChange (K := Ω) H
  have hX (τ) : Q Ω (X τ) ↔ Q L H :=
    letI := (τ : L →+* Ω).toAlgebra
    hQ L Ω H
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := Ω) (.of k (Algebra.WeilRestriction k L H)) ≅
      FiniteTypeCommHopfAlgCat.iteratedTensorProduct Ω X :=
    ObjectProperty.isoMk _ <| CommHopfAlgCat.baseChangeWeilRestrictionIso k L Ω H.obj ≪≫
      eqToIso (FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj Ω X).symm
  have : Nonempty (L →ₐ[k] Ω) := ⟨IsAlgClosed.lift⟩
  rw [← hQ k Ω, (Q Ω).prop_iff_of_iso e, hprod, forall_congr' hX, forall_const]

end TauCeti
