/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Descent of radical families

The unipotent radical and the solvable radical of an affine group of finite type over a field are
both the largest closed subgroup satisfying conditions that are preserved by isomorphisms and
preserved and reflected by field extensions. This file proves once, for every family of closed
subgroups of this kind, that the subgroup commutes with separable algebraic field extensions, and
with every field extension when the ground field is perfect.

A *radical family* assigns to each affine group `G` of finite type over each field a closed
subgroup `R(G)`, in such a way that isomorphisms preserve it, `R(G)_L` is contained in `R(G_L)`
for every field extension `L`, and `R(G)` contains every closed subgroup of `G` whose base change
is `R(G_L)`. For a radical family, `R(G_L)` is defined over the ground field exactly when it is
`R(G)_L`. This holds along surjective field maps because every Hopf ideal descends
(`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_surjective`), and along extensions `L / F` whose
automorphism group has fixed field `F` because `R(G_L)` is stable under every automorphism
(`TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff`). Such are the Galois extensions
and the algebraically closed extensions of a perfect field. A radical family that commutes with an
extension commutes with every intermediate extension, so it commutes with every separable
algebraic extension, by passing to a separable closure, and with every extension of a perfect
field, by passing to an algebraic closure of the extension field.

Over an imperfect field the member of a radical family need not commute with an inseparable
extension. Its triviality over an algebraic closure is nevertheless invariant under every
extension of the ground field, because an algebraic closure is perfect. This is the invariance of
reductivity and of semisimplicity under field extension.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily`: the radical families of Hopf ideals.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.exists_baseChangeHopfIdeal_eq_iff`: the
  member of a radical family after a field extension descends exactly when it is the base change
  of the member over the ground field.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_surjective`: a
  radical family commutes with surjective field maps.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.mapScalarsHopfIdeal_algEquiv_eq`: algebra
  equivalences of extension fields preserve a radical family.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_isInvariant`: a
  radical family commutes with field extensions whose automorphism group has fixed field the
  ground field.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_isScalarTower`: a
  radical family that commutes with a field extension commutes with every intermediate extension.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq`: a radical family
  commutes with separable algebraic field extensions.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.baseChangeHopfIdeal_eq_of_perfectField`: a
  radical family commutes with every extension of a perfect field.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily.
    algebraicClosure_baseChange_eq_augmentation_iff`:
  triviality of the member over an algebraic closure is invariant under every field extension.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 19.1 and 19.9, for the solvable radical
  and the unipotent radical along a separable extension.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), Proposition 1.1.9,
  for the unipotent radical along separable extensions, which include every extension of a
  perfect field.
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
theorem mapScalarsHopfIdeal_algEquiv_eq (hR : IsRadicalFamily R) (e : K ≃ₐ[k] E)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapScalarsHopfIdeal (e : K →ₐ[k] E) (R K (baseChange (K := K) H)) =
      R E (baseChange (K := E) H) := by
  let _ : Algebra K E := (e : K →ₐ[k] E).toRingHom.toAlgebra
  have _ : IsScalarTower k K E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [mapScalarsHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso (e : K →ₐ[k] E)
      (e : K →ₐ[k] E).algebraMap_toAlgebra_apply,
    hR.baseChangeHopfIdeal_eq_of_surjective _ e.surjective]
  exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k E H).symm

/-- A radical family commutes with base change along a field extension `K / k` whose automorphism
group has fixed field `k`. Galois extensions are of this kind, and so is every algebraically
closed extension of a perfect field. -/
theorem baseChangeHopfIdeal_eq_of_isInvariant (hR : IsRadicalFamily R)
    [Algebra.IsInvariant k K (K ≃ₐ[k] K)] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  (hR.exists_baseChangeHopfIdeal_eq_iff H).mp
    ((CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (H := H.obj)
      (R K (baseChange (K := K) H))).mpr fun σ ↦ hR.mapScalarsHopfIdeal_algEquiv_eq σ H).exists

/-- A radical family that commutes with a field extension `Ω / k` commutes with every intermediate
extension `K / k`. -/
theorem baseChangeHopfIdeal_eq_of_isScalarTower (hR : IsRadicalFamily R)
    {Ω : Type u} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) (R k H) = R Ω (baseChange (K := Ω) H)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) := by
  -- The base change to `K` of the member over `k` becomes the member over `Ω` after extension
  -- to `Ω`, so the member over `K` descends to it.
  have hΩ : CommHopfAlgCat.baseChangeHopfIdeal (K := Ω)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H)) =
      R Ω (baseChange (K := Ω) (baseChange (K := K) H)) := by
    rw [baseChangeHopfIdeal_baseChangeHopfIdeal k Ω (E := K), h]
    exact hR.comapOfSurjective_eq (baseChangeTowerIso (E := K) k Ω H)
  exact CommHopfAlgCat.baseChangeHopfIdeal_injective (K := Ω) <|
    hΩ.trans ((hR.exists_baseChangeHopfIdeal_eq_iff _).mp ⟨_, hΩ⟩).symm

/-- **A radical family commutes with separable algebraic field extensions.** -/
theorem baseChangeHopfIdeal_eq (hR : IsRadicalFamily R) [Algebra.IsSeparable k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) := by
  -- The separable closure of `k` is a Galois extension of `k` containing `K`.
  let ι : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  let _ : Algebra K (SeparableClosure k) := ι.toAlgebra
  have : IsScalarTower k K (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  exact hR.baseChangeHopfIdeal_eq_of_isScalarTower H
    (hR.baseChangeHopfIdeal_eq_of_isInvariant (K := SeparableClosure k) H)

/-- **A radical family commutes with every extension of a perfect field.** The extension `K / k`
may be transcendental (not necessarily algebraic). -/
theorem baseChangeHopfIdeal_eq_of_perfectField (hR : IsRadicalFamily R) [PerfectField k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (R k H) = R K (baseChange (K := K) H) :=
  -- An algebraic closure of `K` is an algebraically closed extension of the perfect field `k`,
  -- so its automorphisms over `k` fix only `k`.
  hR.baseChangeHopfIdeal_eq_of_isScalarTower H
    (hR.baseChangeHopfIdeal_eq_of_isInvariant (K := AlgebraicClosure K) H)

/-- Isomorphic groups have simultaneously trivial members of a radical family. -/
theorem eq_augmentation_iff_of_iso (hR : IsRadicalFamily R)
    {H H' : FiniteTypeCommHopfAlgCat.{u, u} k} (e : H ≅ H') :
    R k H = HopfIdeal.augmentation k H ↔ R k H' = HopfIdeal.augmentation k H' := by
  rw [← hR.comapOfSurjective_eq e, ← HopfIdeal.comapOfSurjective_augmentation (toBialgHom e.hom)
    (ConcreteCategory.bijective_of_isIso e.hom).2,
    HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff]

/-- Over a perfect field, triviality of the member of a radical family is preserved and reflected
by every field extension. -/
theorem baseChange_eq_augmentation_iff_of_perfectField (hR : IsRadicalFamily R) [PerfectField k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    R K (baseChange (K := K) H) = HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      R k H = HopfIdeal.augmentation k H := by
  rw [← hR.baseChangeHopfIdeal_eq_of_perfectField,
    CommHopfAlgCat.baseChangeHopfIdeal_eq_augmentation_iff]

/-- **Geometric triviality of a radical family is invariant under every field extension.** For a
field extension `K / k`, which may be transcendental or inseparable, the member over an algebraic
closure of `K` of the group extended to `K` is trivial exactly when the member over an algebraic
closure of `k` is. Neither `k` nor `K` needs to be perfect. -/
theorem algebraicClosure_baseChange_eq_augmentation_iff (hR : IsRadicalFamily R)
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    R (AlgebraicClosure K) (baseChange (K := AlgebraicClosure K) (baseChange (K := K) H)) =
        HopfIdeal.augmentation (AlgebraicClosure K)
          (baseChange (K := AlgebraicClosure K) (baseChange (K := K) H)) ↔
      R (AlgebraicClosure k) (baseChange (K := AlgebraicClosure k) H) =
        HopfIdeal.augmentation (AlgebraicClosure k) (baseChange (K := AlgebraicClosure k) H) := by
  -- An algebraic closure of `K` is an extension of the perfect field `AlgebraicClosure k`.
  let ι : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := ι.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  rw [hR.eq_augmentation_iff_of_iso (baseChangeTowerIso (E := K) k (AlgebraicClosure K) H),
    ← hR.eq_augmentation_iff_of_iso
      (baseChangeTowerIso (E := AlgebraicClosure k) k (AlgebraicClosure K) H),
    hR.baseChange_eq_augmentation_iff_of_perfectField]

end IsRadicalFamily

end TauCeti.FiniteTypeCommHopfAlgCat
