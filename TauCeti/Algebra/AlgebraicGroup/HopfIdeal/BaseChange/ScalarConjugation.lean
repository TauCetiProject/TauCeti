/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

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
is fixed by all `σ` if each `σ(P)` is conjugate to `P`; this is
`TauCeti.HopfIdeal.HasStableConjugacyClass`. It holds if `P` has a conjugate that is defined over
`k`. The converse is a descent statement and needs hypotheses on `G` and `P`.

## Main definitions

* `TauCeti.HopfIdeal.HasStableConjugacyClass`: the conjugacy class of a closed subgroup of `G_L` is
  stable under the automorphisms of `L` over `k`.

## Main results

* `BialgHom.surjective_scalarConj_iff`: scalar conjugation of a coordinate map preserves and
  reflects surjectivity.
* `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal_comapOfSurjective`: scalar automorphisms and the
  direct image of a closed subgroup under a closed immersion.
* `TauCeti.HopfIdeal.hasStableConjugacyClass_conjugate_iff`: stability depends only on the conjugacy
  class.
* `TauCeti.HopfIdeal.hasStableConjugacyClass_iff_forall_mem_orbit`: stability of the class as a set
  of closed subgroups.
* `TauCeti.HopfIdeal.hasStableConjugacyClass_of_conjugate_eq_baseChangeHopfIdeal`: the class of a
  closed subgroup with a conjugate defined over `k` is stable.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti.CommHopfAlgCat

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
  {H H' : _root_.CommHopfAlgCat k}

/-- Membership in the conjugate `σ(I)` of a Hopf ideal is tested by the action of `σ⁻¹` on the
scalar factor. -/
theorem mem_mapBaseChangeHopfIdeal_iff_inv_smul_mem (σ : L ≃ₐ[k] L)
    (I : HopfIdeal L (baseChange (K := L) H)) (y : L ⊗[k] H) :
    y ∈ mapBaseChangeHopfIdeal σ I ↔ σ⁻¹ • y ∈ I := by
  rw [mem_mapBaseChangeHopfIdeal_iff, ← ScalarAut.tensorProductMap_eq_smul]
  rfl

/-- The identity automorphism of the scalars fixes every Hopf ideal. -/
@[simp]
theorem mapBaseChangeHopfIdeal_one (I : HopfIdeal L (baseChange (K := L) H)) :
    mapBaseChangeHopfIdeal (1 : L ≃ₐ[k] L) I = I :=
  mapBaseChangeHopfIdeal_refl I

/-- Conjugation of Hopf ideals by scalar automorphisms is a left action. -/
theorem mapBaseChangeHopfIdeal_mul (σ τ : L ≃ₐ[k] L) (I : HopfIdeal L (baseChange (K := L) H)) :
    mapBaseChangeHopfIdeal (σ * τ) I = mapBaseChangeHopfIdeal σ (mapBaseChangeHopfIdeal τ I) :=
  mapBaseChangeHopfIdeal_trans τ σ I

/-- A morphism of scalar-extended bialgebras is surjective exactly when its conjugate by a scalar
automorphism is. -/
@[simp]
theorem _root_.BialgHom.surjective_scalarConj_iff {k K A B : Type*} [CommSemiring k]
    [CommSemiring K] [Algebra k K] [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
    (σ : K ≃ₐ[k] K) {f : K ⊗[k] A →ₐc[K] K ⊗[k] B} :
    Function.Surjective (f.scalarConj σ) ↔ Function.Surjective f := by
  have h : ⇑(f.scalarConj σ) = MulAction.toPerm σ ∘ f ∘ MulAction.toPerm σ⁻¹ :=
    funext (BialgHom.scalarConj_apply σ f)
  rw [h, Equiv.comp_surjective, Equiv.surjective_comp]

/-- **Scalar automorphisms commute with direct images under closed immersions.** In coordinates, `f`
is surjective and the inverse image under `f` of a Hopf ideal `I` satisfies
`σ(f⁻¹(I)) = σ(f)⁻¹(σ(I))`. -/
theorem mapBaseChangeHopfIdeal_comapOfSurjective (σ : L ≃ₐ[k] L)
    (f : L ⊗[k] H' →ₐc[L] L ⊗[k] H) (hf : Function.Surjective f)
    (I : HopfIdeal L (baseChange (K := L) H)) :
    mapBaseChangeHopfIdeal (H := H') σ (I.comapOfSurjective f hf) =
      (mapBaseChangeHopfIdeal σ I).comapOfSurjective (f.scalarConj σ)
        ((BialgHom.surjective_scalarConj_iff σ).mpr hf) := by
  ext y
  rw [mem_mapBaseChangeHopfIdeal_iff_inv_smul_mem, HopfIdeal.mem_comapOfSurjective,
    HopfIdeal.mem_comapOfSurjective, mem_mapBaseChangeHopfIdeal_iff_inv_smul_mem,
    BialgHom.scalarConj_apply]
  exact (congrArg (· ∈ I) (inv_smul_smul σ (f (σ⁻¹ • y)))).symm.to_iff

end TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

open TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : _root_.CommHopfAlgCat.{u} k}

/-- The conjugacy class of a closed subgroup `P` of `G_L` under `G(L)` is stable under the
automorphisms of `L` over `k`: for every `σ`, the subgroup `σ(P)` is conjugate to `P`. -/
def HasStableConjugacyClass (P : HopfIdeal L (baseChange (K := L) H)) : Prop :=
  ∀ σ : L ≃ₐ[k] L, ∃ g : WithConv (baseChange (K := L) H →ₐ[L] L),
    P.conjugate g = mapBaseChangeHopfIdeal σ P

variable {P : HopfIdeal L (baseChange (K := L) H)}

/-- The conjugacy class of `P` is stable exactly when every `σ(P)` is conjugate to `P`. -/
theorem hasStableConjugacyClass_iff :
    P.HasStableConjugacyClass ↔
      ∀ σ : L ≃ₐ[k] L, ∃ g : WithConv (baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = mapBaseChangeHopfIdeal σ P :=
  Iff.rfl

/-- The conjugacy class of a closed subgroup defined over `k` is stable. -/
@[simp]
theorem hasStableConjugacyClass_baseChangeHopfIdeal (J : HopfIdeal k H) :
    (baseChangeHopfIdeal (K := L) J).HasStableConjugacyClass := fun σ ↦
  ⟨1, by rw [conjugate_one, mapBaseChangeHopfIdeal_baseChangeHopfIdeal]⟩

/-- Stability of the conjugacy class passes to conjugate subgroups, since
`σ(h P h⁻¹) = σ(h) σ(P) σ(h)⁻¹`. -/
theorem HasStableConjugacyClass.conjugate (hP : P.HasStableConjugacyClass)
    (h : WithConv (baseChange (K := L) H →ₐ[L] L)) :
    (P.conjugate h).HasStableConjugacyClass := fun σ ↦ by
  obtain ⟨g, hg⟩ := hP σ
  -- The conjugate by `σ` of the coordinate map of `Ad(h)` is the coordinate map of `Ad(σ(h))`.
  have hid : (_root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := L) H))).scalarConj σ =
      _root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := L) H)) := by
    rw [hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
  have hσ := scalarConj_innerConjugation σ h (𝟙 (baseChange (K := L) H))
  rw [Category.comp_id, hid, _root_.CommHopfAlgCat.ofHom_hom, Category.comp_id,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom] at hσ
  refine ⟨(SemilinearAut.standard H σ).toPointsAut h * g * h⁻¹, ?_⟩
  rw [conjugate_mul, conjugate_inv_conjugate, conjugate_mul, hg, conjugate_eq_comapOfSurjective,
    conjugate_eq_comapOfSurjective, mapBaseChangeHopfIdeal_comapOfSurjective]
  congr 1
  exact hσ.symm

/-- Stability is a property of the conjugacy class. -/
@[simp]
theorem hasStableConjugacyClass_conjugate_iff (h : WithConv (baseChange (K := L) H →ₐ[L] L)) :
    (P.conjugate h).HasStableConjugacyClass ↔ P.HasStableConjugacyClass :=
  ⟨fun hP ↦ by simpa only [conjugate_inv_conjugate] using hP.conjugate h⁻¹,
    fun hP ↦ hP.conjugate h⟩

/-- A closed subgroup of `G_L` with a conjugate that is defined over `k` has a stable conjugacy
class. -/
theorem hasStableConjugacyClass_of_conjugate_eq_baseChangeHopfIdeal
    {g : WithConv (baseChange (K := L) H →ₐ[L] L)} {J : HopfIdeal k H}
    (h : P.conjugate g = baseChangeHopfIdeal (K := L) J) : P.HasStableConjugacyClass :=
  (hasStableConjugacyClass_conjugate_iff g).mp
    (h ▸ hasStableConjugacyClass_baseChangeHopfIdeal J)

/-- The conjugacy class of `P` is stable exactly when, as a set of closed subgroups, it is mapped
into itself by every automorphism of the scalars. -/
theorem hasStableConjugacyClass_iff_forall_mem_orbit :
    P.HasStableConjugacyClass ↔
      ∀ σ : L ≃ₐ[k] L, ∀ I ∈ MulAction.orbit (WithConv (baseChange (K := L) H →ₐ[L] L)) P,
        mapBaseChangeHopfIdeal σ I ∈
          MulAction.orbit (WithConv (baseChange (K := L) H →ₐ[L] L)) P := by
  refine ⟨fun hP σ ↦ ?_, fun hP σ ↦ hP σ P (MulAction.mem_orbit_self P)⟩
  rintro _ ⟨h, rfl⟩
  obtain ⟨x, hx⟩ := hP.conjugate h σ
  exact ⟨x * h, (conjugate_mul P x h).trans hx⟩

end TauCeti.HopfIdeal
