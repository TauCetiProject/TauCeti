/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CharacteristicZero
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.CharacteristicZero

/-!
# Pinnings as normalized parameterizations of the simple root groups

Let `G` be a reductive group over a field of characteristic zero, with a pinning consisting of a
split maximal torus `T`, a Borel subgroup `B` and a nonzero vector `X_α` in the root space of every
simple root `α`. For every simple root `α` there is exactly one homomorphism `x_α : 𝔾ₐ → G` with
`t x_α(a) t⁻¹ = x_α(α(t) a)` for the points `t` of `T`, whose differential sends the unit tangent
vector to `X_α`. It is a closed immersion onto the root group of `α`.

Conversely, for fixed `T` and `B`, every family of closed immersions `x_α : 𝔾ₐ → G` of weight `α`,
one for every simple root, comes from exactly one pinning. So a pinning is the same as `T`, `B` and
a parameterization of each simple root group.

## Main definitions

* `TauCeti.Pinning.simpleRootHom`: the parameterization `x_α` of the root group of a simple root.

## Main results

* `TauCeti.Pinning.derivationComp_simpleRootHom`: the differential of `x_α` sends the unit tangent
  vector to `X_α`.
* `TauCeti.Pinning.eq_simpleRootHom_iff`: the characterization of `x_α`.
* `TauCeti.Pinning.ext_simpleRootHom`: a pinning is determined by `T`, `B` and the `x_α`.
* `TauCeti.Pinning.rescale_simpleRootHom`, `TauCeti.Pinning.reindex_simpleRootHom` and
  `TauCeti.Pinning.comapOfIso_simpleRootHom`: the parameterizations of a pinning after a change of
  the root vectors, of the coordinates on the torus, and of the group.
* `TauCeti.SplitMaximalTorus.existsUnique_pinning_simpleRootHom_eq`: every family of
  parameterizations of the simple root groups comes from a unique pinning.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning_simpleRootHom`: the pinning given by a system of
  root groups `x_i` has the `x_i` of the simple roots as its parameterizations.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, §1.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11 and §23.d.
-/

public section

open CategoryTheory Module TauCeti.AdditiveGroup

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ}

namespace Pinning

variable (p : Pinning k H r) (α : {α // p.torus.IsSimpleRoot p.borel α})

private theorem existsUnique_simpleRootHom :
    ∃! x : H ⟶ AdditiveGroup.coordinateHopfAlgebra k,
      x.hom.HasConjugationWeight p.torus.coordinateMap.hom (.ofAdd α.val) ∧
        derivationComp (B := k) x.hom (gaTangentLinearEquiv.symm 1) =
          Derivation.cotangentLinearEquiv (p.rootVector α) :=
  p.torus.existsUnique_hasConjugationWeight α.property.isPositiveRoot.ne_zero
    (by simpa only [LinearEquiv.symm_apply_apply] using p.rootVector_mem α)

/-- **The parameterization `x_α : 𝔾ₐ → G` of the root group of a simple root of a pinning**: the
homomorphism of weight `α` whose differential sends the unit tangent vector to the root vector
`X_α`. -/
noncomputable def simpleRootHom : H ⟶ AdditiveGroup.coordinateHopfAlgebra k :=
  (p.existsUnique_simpleRootHom α).choose

/-- The torus acts on the root group of `α` by `t x_α(a) t⁻¹ = x_α(α(t) a)`. -/
theorem hasConjugationWeight_simpleRootHom :
    (p.simpleRootHom α).hom.HasConjugationWeight p.torus.coordinateMap.hom (.ofAdd α.val) :=
  (p.existsUnique_simpleRootHom α).choose_spec.1.1

/-- **The parameterization `x_α` is normalized by the root vector**: its differential sends the unit
tangent vector to `X_α`. -/
@[simp]
theorem derivationComp_simpleRootHom :
    derivationComp (B := k) (p.simpleRootHom α).hom (gaTangentLinearEquiv.symm 1) =
      Derivation.cotangentLinearEquiv (p.rootVector α) :=
  (p.existsUnique_simpleRootHom α).choose_spec.1.2

variable {p α} in
/-- **The parameterization `x_α` is characterized by its tangent vector.** -/
theorem eq_simpleRootHom_iff {x : H ⟶ AdditiveGroup.coordinateHopfAlgebra k} :
    x = p.simpleRootHom α ↔ derivationComp (B := k) x.hom (gaTangentLinearEquiv.symm 1) =
      Derivation.cotangentLinearEquiv (p.rootVector α) := by
  rw [← derivationComp_simpleRootHom,
    ← BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one]
  exact ⟨fun h ↦ h ▸ rfl, CommHopfAlgCat.hom_ext⟩

/-- The parameterization `x_α` is a closed immersion. -/
theorem simpleRootHom_surjective : Function.Surjective (p.simpleRootHom α).hom :=
  BialgHom.surjective_of_derivationComp_ne_zero <| by
    rw [derivationComp_simpleRootHom]
    exact (LinearEquiv.map_ne_zero_iff _).mpr (p.rootVector_ne_zero α)

/-- **A pinning is determined by its torus, its Borel subgroup and its parameterizations `x_α`.**
The simple roots that index the parameterizations are read off from the torus and the Borel
subgroup. -/
theorem ext_simpleRootHom {P Q : Pinning k H r} (htorus : P.torus = Q.torus)
    (hborel : P.borel = Q.borel)
    (hroot : ∀ α (hP : P.torus.IsSimpleRoot P.borel α) (hQ : Q.torus.IsSimpleRoot Q.borel α),
      P.simpleRootHom ⟨α, hP⟩ = Q.simpleRootHom ⟨α, hQ⟩) :
    P = Q :=
  ext_rootVector htorus hborel fun α hP hQ ↦
    (Derivation.cotangentLinearEquiv (R := k) (B := k)).injective <| by
      rw [← derivationComp_simpleRootHom, hroot α hP hQ, derivationComp_simpleRootHom]

/-- **Rescaling a pinning rescales the parameterizations**: for the pinning with root vectors
`c_α X_α` the parameterization of the root group of `α` is `a ↦ x_α(c_α a)`. -/
theorem rescale_simpleRootHom (c : (ULift.{u} (Fin r) →₀ ℤ) → kˣ)
    (α : {α // (p.rescale c).torus.IsSimpleRoot (p.rescale c).borel α}) :
    (p.rescale c).simpleRootHom α =
      p.simpleRootHom ⟨α.val, (p.isSimpleRoot_rescale_iff c _).mp α.property⟩ ≫
        CommHopfAlgCat.ofHom (scaleBialgHom (c α.val : k)) := by
  rw [eq_comm, eq_simpleRootHom_iff, rescale_rootVector, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_ofHom, derivationComp_scaleBialgHom_comp, derivationComp_simpleRootHom,
    Units.smul_def, map_smul]

/-- **The parameterizations of a reindexed pinning**: for an automorphism `φ` of the character
lattice, the parameterization at `α` is the original one at `φ.symm α`. -/
theorem reindex_simpleRootHom
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))
    (α : {α // (p.reindex φ).torus.IsSimpleRoot (p.reindex φ).borel α}) :
    (p.reindex φ).simpleRootHom α =
      p.simpleRootHom ⟨φ.symm α.val, (p.isSimpleRoot_reindex_iff φ _).mp α.property⟩ := by
  rw [eq_comm, eq_simpleRootHom_iff, reindex_rootVector, derivationComp_simpleRootHom]

/-- **The parameterizations of a transported pinning** are the original ones followed by the
isomorphism of groups. -/
theorem comapOfIso_simpleRootHom {L : CommHopfAlgCat.{u} k} [Algebra.FiniteType k L]
    [Algebra.Smooth k L] (q : Pinning k L r) (e : H ≅ L)
    (α : {α // (q.comapOfIso e).torus.IsSimpleRoot (q.comapOfIso e).borel α}) :
    (q.comapOfIso e).simpleRootHom α =
      e.hom ≫ q.simpleRootHom ⟨α.val, (q.isSimpleRoot_comapOfIso_iff e _).mp α.property⟩ := by
  rw [eq_comm, eq_simpleRootHom_iff, comapOfIso_rootVector, CommHopfAlgCat.hom_comp,
    derivationComp_comp, LinearMap.comp_apply, derivationComp_simpleRootHom]
  exact (Derivation.cotangentLinearEquiv_dualCotangentMap _ _).symm

end Pinning

namespace SplitMaximalTorus

/-- **Pinnings are normalized parameterizations of the simple root groups.** Let `T` be a split
maximal torus of a reductive group over a field of characteristic zero and let `B` be a Borel
subgroup containing `T`. If `x α : 𝔾ₐ → G` is a closed immersion of weight `α` for every simple root
`α` of `(T, B)`, then exactly one pinning has torus `T`, Borel subgroup `B` and the
parameterizations `x α`. The values of `x` at the other characters of `T` do not matter. -/
theorem existsUnique_pinning_simpleRootHom_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (x : (ULift.{u} (Fin r) →₀ ℤ) → (H ⟶ AdditiveGroup.coordinateHopfAlgebra k))
    (hx : ∀ α, T.IsSimpleRoot B α →
      (x α).hom.HasConjugationWeight T.coordinateMap.hom (.ofAdd α))
    (hsurj : ∀ α, T.IsSimpleRoot B α → Function.Surjective (x α).hom) :
    ∃! p : Pinning k H r, p.torus = T ∧ p.borel = B ∧
      ∀ α (hα : p.torus.IsSimpleRoot p.borel α), p.simpleRootHom ⟨α, hα⟩ = x α := by
  have h (p : Pinning k H r) (α) (hα : p.torus.IsSimpleRoot p.borel α) :
      p.simpleRootHom ⟨α, hα⟩ = x α ↔ p.rootVector ⟨α, hα⟩ = Derivation.cotangentLinearEquiv.symm
        (derivationComp (B := k) (x α).hom (gaTangentLinearEquiv.symm 1)) := by
    rw [eq_comm, Pinning.eq_simpleRootHom_iff, LinearEquiv.eq_symm_apply, eq_comm]
  simp only [h]
  refine T.existsUnique_pinning_rootVector_eq hH hB hBT _
    (fun α hα ↦ BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace.mp (hx α hα)) fun α hα ↦
      (LinearEquiv.map_ne_zero_iff _).mpr <|
        derivationComp_gaTangentLinearEquiv_symm_one_ne_zero _
          (derivationComp_injective_of_surjective _ (hsurj α hα))

/-- **The pinning given by root groups is parameterized by them**: the parameterization of the root
group of a simple root `α_i` that belongs to the pinning is the root group `x_i`. -/
@[simp]
theorem RootGroups.pinning_simpleRootHom {T : SplitMaximalTorus k H r} {ι Y : Type*}
    [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base} {B : HopfIdeal k H}
    (D : T.RootGroups P)
    (hG : reductiveCommHopfAlgPropertyOver k (FiniteTypeCommHopfAlgCat.of k H))
    (hBorel : B.IsBorelOver k H) (hT : B ≤ T.definingIdeal)
    (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i) (i : b.support) :
    (D.pinning hG hBorel hT).simpleRootHom (D.pinningSimpleRootEquiv hG hBorel hT hB i) =
      D.rootHom i := by
  rw [eq_comm, Pinning.eq_simpleRootHom_iff, pinning_rootVector, LinearEquiv.apply_symm_apply,
    rootVector_def]

end SplitMaximalTorus

end TauCeti
