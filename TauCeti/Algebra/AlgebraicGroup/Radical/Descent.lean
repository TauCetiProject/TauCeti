/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import Mathlib.FieldTheory.IsSepClosed

/-!
# Descent of radical families

The unipotent radical and the solvable radical of an affine group of finite type over a field are
both the largest closed subgroup satisfying conditions that are preserved by isomorphisms and
preserved and reflected by field extensions. This file proves once, for every family of closed
subgroups of this kind, that the subgroup commutes with separable algebraic field extensions.

A *radical family* assigns to each affine group `G` of finite type over each field a closed
subgroup `R(G)`, in such a way that isomorphisms preserve it, `R(G)_L` is contained in `R(G_L)`
for every field extension `L`, and `R(G)` contains every closed subgroup of `G` whose base change
is `R(G_L)`. For a radical family, `R(G_L)` is defined over the ground field exactly when it is
`R(G)_L`. This holds along surjective field maps because every Hopf ideal descends
(`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_surjective`), along Galois extensions because
`R(G_L)` is Galois stable (`TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff`), and
hence along every separable algebraic extension, by passing to a separable closure.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily`: the radical families of Hopf ideals.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.exists_baseChangeHopfIdeal_eq_iff`: the
  member of a radical family after a field extension descends exactly when it is the base change
  of the member over the ground field.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_surjective`: a
  radical family commutes with surjective field maps.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.mapBaseChangeHopfIdeal_eq`: algebra
  equivalences of extension fields preserve a radical family.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq`: a radical family
  commutes with separable algebraic field extensions.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 19.1 and 19.9, for the solvable radical
  and the unipotent radical along a separable extension.
-/

public section

namespace TauCeti.FiniteTypeCommHopfAlgCat

open CategoryTheory

universe u

/-- A family of Hopf ideals `R F H`, one for each finite-type commutative Hopf algebra `H` over
each field `F`, is a *radical family* when the closed subgroups `R(G)` it cuts out are preserved
by isomorphisms, satisfy `R(G)_L ≤ R(G_L)` for every field extension `L / F`, and contain every
closed subgroup of `G` whose base change to `L` is `R(G_L)`.

The inequalities are stated for the Hopf ideals, so they are the reverse of the inclusions of
closed subgroups. The unipotent radical and the solvable radical are radical families: each is
the largest closed subgroup satisfying conditions that are preserved by isomorphisms and
preserved and reflected by field extensions. -/
structure IsRadicalFamily
    (R : ∀ (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F), HopfIdeal F H) :
    Prop where
  /-- An isomorphism pulls the member for its target back to the member for its source. -/
  comapOfSurjective_eq {F : Type u} [Field F] {H H' : FiniteTypeCommHopfAlgCat.{u, u} F}
    (e : H ≅ H') :
    (R F H').comapOfSurjective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2 =
      R F H
  /-- The member after a field extension is contained in the base change of the member over the
  ground field. -/
  baseChange_le {F L : Type u} [Field F] [Field L] [Algebra F L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} F) :
    R L (baseChange (K := L) H) ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := L) (R F H)
  /-- The member over the ground field is contained in every Hopf ideal whose base change is the
  member after a field extension. -/
  le_of_baseChangeHopfIdeal_eq {F L : Type u} [Field F] [Field L] [Algebra F L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} F) (J : HopfIdeal F H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := L) J = R L (baseChange (K := L) H) → R F H ≤ J

namespace IsRadicalFamily

variable {R : ∀ (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F), HopfIdeal F H}
variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

/-- Along any field extension `K / k`, the member of a radical family for `K ⊗[k] H` descends to
a Hopf ideal over `k` if and only if it is the base change of the member for `H`. -/
theorem exists_baseChangeHopfIdeal_eq_iff (hR : IsRadicalFamily R)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (∃ J : HopfIdeal k H,
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = R K (baseChange (K := K) H)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  ⟨fun ⟨J, hJ⟩ ↦ le_antisymm
    ((CommHopfAlgCat.baseChangeHopfIdeal_mono (hR.le_of_baseChangeHopfIdeal_eq H J hJ)).trans_eq hJ)
    (hR.baseChange_le H), fun h ↦ ⟨R k H, h⟩⟩

/-- A radical family commutes with scalar extension along a surjective map of fields. -/
theorem baseChangeHopfIdeal_eq_of_surjective (hR : IsRadicalFamily R)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (h : Function.Surjective (algebraMap k K)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  (hR.exists_baseChangeHopfIdeal_eq_iff H).mp
    (CommHopfAlgCat.baseChangeHopfIdeal_surjective (H := H.obj) h _)

/-- A `k`-algebra equivalence between extension fields transports the member of a radical family
over the source field to the member over the target field. -/
theorem mapBaseChangeHopfIdeal_eq (hR : IsRadicalFamily R) (e : K ≃ₐ[k] E)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e (R K (baseChange (K := K) H)) =
      R E (baseChange (K := E) H) := by
  let _ : Algebra K E := e.toRingHom.toAlgebra
  have _ : IsScalarTower k K E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e (fun _ ↦ rfl),
    hR.baseChangeHopfIdeal_eq_of_surjective _ e.surjective]
  exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k E H).symm

/-- A radical family commutes with base change along a Galois extension: its member over the
extension field is Galois stable, hence descends. -/
private theorem baseChangeHopfIdeal_eq_of_isGalois (hR : IsRadicalFamily R) [IsGalois k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  (hR.exists_baseChangeHopfIdeal_eq_iff H).mp
    ((CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (H := H.obj)
      (R K (baseChange (K := K) H))).mpr fun σ ↦ hR.mapBaseChangeHopfIdeal_eq σ H).exists

/-- **A radical family commutes with separable algebraic field extensions.** Both the ground
field and the extension field have the separable closure of the ground field as a Galois
extension, and faithful flatness reflects the resulting equality. -/
theorem baseChangeHopfIdeal_eq (hR : IsRadicalFamily R) [Algebra.IsSeparable k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) := by
  let Ω := SeparableClosure k
  let ι : K →ₐ[k] Ω := IsSepClosed.lift
  let _ : Algebra K Ω := ι.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois k K Ω
  apply CommHopfAlgCat.baseChangeHopfIdeal_injective (K := Ω)
  rw [baseChangeHopfIdeal_baseChangeHopfIdeal k Ω (E := K),
    hR.baseChangeHopfIdeal_eq_of_isGalois (K := Ω) H,
    hR.baseChangeHopfIdeal_eq_of_isGalois (K := Ω) (baseChange (K := K) H)]
  exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k Ω H)

end IsRadicalFamily

end TauCeti.FiniteTypeCommHopfAlgCat
