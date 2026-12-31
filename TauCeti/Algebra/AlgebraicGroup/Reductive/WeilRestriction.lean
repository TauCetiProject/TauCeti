/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
import TauCeti.Algebra.AlgebraicGroup.Semisimple.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# Weil restriction of reductive groups

Let `L / k` be a finite separable field extension and `G` an affine group of finite type over `L`.
The Weil restriction `Res_{L/k} G` is reductive if and only if `G` is reductive, and semisimple if
and only if `G` is semisimple.

Both properties may be tested over an algebraic closure `Ω` of `k`, where `Res_{L/k} G` becomes the
product of the conjugates of `G` along the embeddings `τ : L → Ω`
(`TauCeti.CommHopfAlgCat.baseChangeWeilRestrictionIso`). A finite product is reductive if and only
if every factor is, and the conjugate of `G` along `τ` is the base change of `G` along the field
extension `τ`, so it is reductive if and only if `G` is.

Separability cannot be dropped: `Res_{L/k} 𝔾ₘ` is not reductive for a nontrivial finite purely
inseparable extension `L / k`, by
`TauCeti.Algebra.WeilRestriction.not_reductive_multiplicativeGroup_of_isPurelyInseparable`.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.weilRestriction_iff`: `Res_{L/k} G` is reductive if and only
  if `G` is.
* `TauCeti.reductiveCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction`: the same for a group
  isomorphic to `Res_{L/k} G`.
* `TauCeti.semisimpleCommHopfAlgProperty.weilRestriction_iff`: `Res_{L/k} G` is semisimple if and
  only if `G` is.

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

/-- Let `Q` be a property of affine groups of finite type over fields that is invariant under
extension of the ground field and holds for a finite product exactly when it holds for every factor.
Then `Res_{L/k} G` has the property `Q` if and only if `G` has it. -/
private theorem prop_weilRestriction_iff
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

/-- **The Weil restriction of an affine group along a finite separable field extension is reductive
if and only if the group is.** -/
theorem reductiveCommHopfAlgProperty.weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    reductiveCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      reductiveCommHopfAlgProperty L H :=
  prop_weilRestriction_iff reductiveCommHopfAlgProperty
    (fun _ _ _ _ _ ↦ reductiveCommHopfAlgProperty.baseChange_iff)
    (fun _ _ _ _ _ ↦ reductiveCommHopfAlgProperty.iteratedTensorProduct_iff) H

/-- An affine group over `k` that is isomorphic to the Weil restriction of an affine group `G` along
a finite separable field extension is reductive if and only if `G` is. -/
theorem reductiveCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction
    {R : FiniteTypeCommHopfAlgCat.{u, u} k} {H : FiniteTypeCommHopfAlgCat.{u, u} L}
    (e : R ≃ₐc[k] Algebra.WeilRestriction k L H) :
    reductiveCommHopfAlgProperty k R ↔ reductiveCommHopfAlgProperty L H :=
  ((reductiveCommHopfAlgProperty k).prop_iff_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk e))).trans (weilRestriction_iff H)

/-- **The Weil restriction of an affine group along a finite separable field extension is semisimple
if and only if the group is.** -/
theorem semisimpleCommHopfAlgProperty.weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    semisimpleCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      semisimpleCommHopfAlgProperty L H :=
  prop_weilRestriction_iff semisimpleCommHopfAlgProperty
    (fun _ _ _ _ _ ↦ semisimpleCommHopfAlgProperty.baseChange_iff)
    (fun _ _ _ _ _ ↦ semisimpleCommHopfAlgProperty.iteratedTensorProduct_iff) H

end TauCeti
