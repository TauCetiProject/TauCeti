/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation

/-!
# Scalar automorphisms and conjugacy of closed subgroups

Let `G` be an affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let `L`
be a commutative `k`-algebra. An automorphism `σ` of `L` over `k` carries a closed subgroup `P` of
the extended group `G_L` to its conjugate `σ(P)`, whose defining Hopf ideal is
`TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal σ` of the one of `P`. Conjugation by `σ` commutes
with direct images: `σ(f(P)) = σ(f)(σ(P))` for a closed immersion `f` of affine groups over `L`,
which is given by a surjective coordinate map. In particular `σ(g P g⁻¹) = σ(g) σ(P) σ(g)⁻¹` for
`g ∈ G(L)`.

Hence `σ` acts on the conjugacy classes of closed subgroups of `G_L` under `G(L)`. The class of `P`
is fixed by all `σ` if each `σ(P)` is conjugate to `P`. We then call it *Galois-stable*; the
predicate is `TauCeti.HopfIdeal.HasGaloisStableConjugacyClass`. This is not stable conjugacy, the
relation between rational elements that are conjugate over an algebraic closure. The class of `P` is
Galois-stable if `P` has a conjugate that is defined over `k`. The converse is a descent statement
and needs hypotheses on `G` and `P`.

## Main definitions

* `TauCeti.HopfIdeal.HasGaloisStableConjugacyClass`: the conjugacy class of a closed subgroup of
  `G_L` is stable under the automorphisms of `L` over `k`.

## Main results

* `TauCeti.HopfIdeal.mapBaseChangeHopfIdeal_comapOfSurjective`: scalar automorphisms and the
  direct image of a closed subgroup under a closed immersion.
* `TauCeti.HopfIdeal.hasGaloisStableConjugacyClass_conjugate_iff`: Galois stability depends only on
  the conjugacy class.
* `TauCeti.HopfIdeal.hasGaloisStableConjugacyClass_mapBaseChangeHopfIdeal_iff`: the class of `P` is
  Galois-stable exactly when the class of `σ(P)` is.
* `TauCeti.HopfIdeal.hasGaloisStableConjugacyClass_iff_forall_mem_orbit`: Galois stability of the
  class as a set of closed subgroups.
* `TauCeti.HopfIdeal.hasGaloisStableConjugacyClass_of_conjugate_eq_baseChangeHopfIdeal`: the class
  of a closed subgroup with a conjugate defined over `k` is Galois-stable.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti.HopfIdeal

open TauCeti.CommHopfAlgCat

section Definition

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] {H : _root_.CommHopfAlgCat k}

/-- **Scalar automorphisms commute with direct images under closed immersions.** In coordinates, `f`
is surjective and the inverse image under `f` of a Hopf ideal `I` satisfies
`σ(f⁻¹(I)) = σ(f)⁻¹(σ(I))`. -/
theorem mapBaseChangeHopfIdeal_comapOfSurjective {H' : _root_.CommHopfAlgCat k}
    (I : HopfIdeal L (baseChange (K := L) H)) (σ : L ≃ₐ[k] L)
    (f : L ⊗[k] H' →ₐc[L] L ⊗[k] H) (hf : Function.Surjective f) :
    mapBaseChangeHopfIdeal (H := H') σ (I.comapOfSurjective f hf) =
      (mapBaseChangeHopfIdeal σ I).comapOfSurjective (f.scalarConj σ)
        ((f.scalarConj_surjective_iff σ).mpr hf) := by
  ext y
  rw [mem_mapBaseChangeHopfIdeal_iff, mem_comapOfSurjective, mem_comapOfSurjective,
    BialgHom.scalarConj_apply, mem_mapBaseChangeHopfIdeal_iff, ScalarAut.tensorProductMap_eq_smul,
    ScalarAut.tensorProductMap_eq_smul, ← AlgEquiv.aut_inv, ScalarAut.inv_smul_smul_tensor]

/-- The conjugacy class of a closed subgroup `P` of `G_L` under `G(L)` is *Galois-stable*, that is,
stable under the automorphisms of `L` over `k`: for every `σ`, the subgroup `σ(P)` is conjugate to
`P`. -/
def HasGaloisStableConjugacyClass (P : HopfIdeal L (baseChange (K := L) H)) : Prop :=
  ∀ σ : L ≃ₐ[k] L, ∃ g : WithConv (baseChange (K := L) H →ₐ[L] L),
    P.conjugate g = mapBaseChangeHopfIdeal σ P

/-- The conjugacy class of `P` is Galois-stable exactly when every `σ(P)` is conjugate to `P`. -/
theorem hasGaloisStableConjugacyClass_iff {P : HopfIdeal L (baseChange (K := L) H)} :
    P.HasGaloisStableConjugacyClass ↔
      ∀ σ : L ≃ₐ[k] L, ∃ g : WithConv (baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = mapBaseChangeHopfIdeal σ P :=
  Iff.rfl

/-- The conjugacy class of a closed subgroup defined over `k` is Galois-stable. -/
@[simp]
theorem hasGaloisStableConjugacyClass_baseChangeHopfIdeal (J : HopfIdeal k H) :
    (baseChangeHopfIdeal (K := L) J).HasGaloisStableConjugacyClass := fun σ ↦
  ⟨1, by rw [conjugate_one, mapBaseChangeHopfIdeal_baseChangeHopfIdeal]⟩

/-- Galois stability of the conjugacy class of `P` passes to `σ(P)`, since `τ(σ(P))` and `σ(P)` are
both conjugate to `P`. -/
theorem HasGaloisStableConjugacyClass.mapBaseChangeHopfIdeal
    {P : HopfIdeal L (baseChange (K := L) H)} (hP : P.HasGaloisStableConjugacyClass)
    (σ : L ≃ₐ[k] L) : (mapBaseChangeHopfIdeal σ P).HasGaloisStableConjugacyClass := fun τ ↦ by
  obtain ⟨g, hg⟩ := hP σ
  obtain ⟨h, hh⟩ := hP (σ.trans τ)
  exact ⟨h * g⁻¹, by
    rw [← mapBaseChangeHopfIdeal_trans, ← hh, ← hg, conjugate_mul, conjugate_inv_conjugate]⟩

/-- The conjugacy class of `σ(P)` is Galois-stable exactly when the class of `P` is. -/
@[simp]
theorem hasGaloisStableConjugacyClass_mapBaseChangeHopfIdeal_iff
    (P : HopfIdeal L (baseChange (K := L) H)) (σ : L ≃ₐ[k] L) :
    (mapBaseChangeHopfIdeal σ P).HasGaloisStableConjugacyClass ↔
      P.HasGaloisStableConjugacyClass :=
  ⟨fun hP ↦ by simpa only [mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal] using
    hP.mapBaseChangeHopfIdeal σ.symm, fun hP ↦ hP.mapBaseChangeHopfIdeal σ⟩

end Definition

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : _root_.CommHopfAlgCat.{u} k}
  {P : HopfIdeal L (baseChange (K := L) H)}

/-- Galois stability of the conjugacy class passes to conjugate subgroups, since
`σ(h P h⁻¹) = σ(h) σ(P) σ(h)⁻¹`. -/
theorem HasGaloisStableConjugacyClass.conjugate (hP : P.HasGaloisStableConjugacyClass)
    (h : WithConv (baseChange (K := L) H →ₐ[L] L)) :
    (P.conjugate h).HasGaloisStableConjugacyClass := fun σ ↦ by
  obtain ⟨g, hg⟩ := hP σ
  obtain ⟨t, rfl⟩ := (GaloisPoints.baseChangeEquiv k L H).surjective h
  -- The conjugate by `σ` of the coordinate map of `Ad(t)` is the coordinate map of `Ad(σ(t))`.
  have hσ := GaloisPoints.scalarConj_conjIso σ t
  rw [GaloisPoints.conjIso_def, GaloisPoints.conjIso_def,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom] at hσ
  refine ⟨GaloisPoints.baseChangeEquiv k L H (σ • t) * g *
    (GaloisPoints.baseChangeEquiv k L H t)⁻¹, ?_⟩
  rw [conjugate_mul, conjugate_inv_conjugate, conjugate_mul, hg, conjugate_eq_comapOfSurjective,
    conjugate_eq_comapOfSurjective, mapBaseChangeHopfIdeal_comapOfSurjective]
  congr 1
  exact hσ.symm

/-- Galois stability is a property of the conjugacy class. -/
@[simp]
theorem hasGaloisStableConjugacyClass_conjugate_iff (P : HopfIdeal L (baseChange (K := L) H))
    (h : WithConv (baseChange (K := L) H →ₐ[L] L)) :
    (P.conjugate h).HasGaloisStableConjugacyClass ↔ P.HasGaloisStableConjugacyClass :=
  ⟨fun hP ↦ by simpa only [conjugate_inv_conjugate] using hP.conjugate h⁻¹,
    fun hP ↦ hP.conjugate h⟩

/-- A closed subgroup of `G_L` with a conjugate that is defined over `k` has a Galois-stable
conjugacy class. -/
theorem hasGaloisStableConjugacyClass_of_conjugate_eq_baseChangeHopfIdeal
    {g : WithConv (baseChange (K := L) H →ₐ[L] L)} {J : HopfIdeal k H}
    (h : P.conjugate g = baseChangeHopfIdeal (K := L) J) : P.HasGaloisStableConjugacyClass :=
  (P.hasGaloisStableConjugacyClass_conjugate_iff g).mp
    (h ▸ hasGaloisStableConjugacyClass_baseChangeHopfIdeal J)

/-- The conjugacy class of `P` is Galois-stable exactly when, as a set of closed subgroups, it is
mapped into itself by every automorphism of the scalars. -/
theorem hasGaloisStableConjugacyClass_iff_forall_mem_orbit :
    P.HasGaloisStableConjugacyClass ↔
      ∀ σ : L ≃ₐ[k] L, ∀ I ∈ MulAction.orbit (WithConv (baseChange (K := L) H →ₐ[L] L)) P,
        mapBaseChangeHopfIdeal σ I ∈
          MulAction.orbit (WithConv (baseChange (K := L) H →ₐ[L] L)) P := by
  refine ⟨fun hP σ ↦ ?_, fun hP σ ↦
    mem_orbit_iff_exists_conjugate_eq.mp (hP σ P (MulAction.mem_orbit_self P))⟩
  intro I hI
  obtain ⟨h, rfl⟩ := mem_orbit_iff_exists_conjugate_eq.mp hI
  rw [← MulAction.orbit_eq_iff.mpr hI]
  exact mem_orbit_iff_exists_conjugate_eq.mpr (hP.conjugate h σ)

end TauCeti.HopfIdeal
