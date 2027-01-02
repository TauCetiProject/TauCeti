/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
import TauCeti.Algebra.MonoidAlgebra.CharEval.Lattice

/-!
# Testing semilinear identities on a split maximal torus

Let `k` be a domain with infinitely many units. A ring homomorphism between two `k`-algebras
may act on coefficients by an automorphism of `k`. We test compatibility of regular functions
with this change of scalars and a map between the character lattices of two split tori.
An identity on compatible `k`-points then holds on compatible points over all such algebras.
-/

public section

open WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum ι' X' Y'}
  {b' : P'.Base} {H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
  [Module.Projective k (Bialgebra.CotangentSpace k H')] {r' : ℕ} {T' : SplitMaximalTorus k H' r'}
  {B' : HopfIdeal k H'}
  {R S : Type*} [CommSemiring R] [CommSemiring S] [iR : Algebra k R] [iS : Algebra k S]

private abbrev CoordinateLattice (r : ℕ) := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)

section

variable [ConnectedSpace (PrimeSpectrum k)]
  (M : T.RootModel B b) (M' : T'.RootModel B' b')
  (e : X →ₗ[ℤ] X') (σ : k ≃+* k)

-- Pulling back along the map of lattices also pulls back coefficients by the inverse of σ.
private noncomputable def transportCoordinates :
    MonoidAlgebra k (CoordinateLattice.{u} r) →+* MonoidAlgebra k (CoordinateLattice.{u} r') :=
  (M.torusHom M' e).hom.toAlgHom.toRingHom.comp
    (MonoidAlgebra.mapRingHom (CoordinateLattice.{u} r) σ.symm.toRingHom)

private theorem transportCoordinates_apply (z : MonoidAlgebra k (CoordinateLattice.{u} r)) :
    M.transportCoordinates M' e σ z =
      (M.torusHom M' e).hom
        (MonoidAlgebra.mapRingHom (CoordinateLattice.{u} r) σ.symm.toRingHom z) :=
  rfl

private theorem eval_transportCoordinates
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X' →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i))))
    (z : MonoidAlgebra k (CoordinateLattice.{u} r)) :
    f ((M'.torusPointsMulEquiv t).ofConv (M.transportCoordinates M' e σ z)) =
      (M.torusPointsMulEquiv t').ofConv z := by
  let s := t.comp e.toAddMonoidHom.toMultiplicative
  let α := MonoidAlgebra.mapRingHom (CoordinateLattice.{u} r) σ.symm.toRingHom
  rw [transportCoordinates_apply, M.torusPointsMulEquiv_apply_hom_torusHom M' e t]
  suffices h : (f.comp (M.torusPointsMulEquiv s).ofConv.toRingHom).comp α =
      (M.torusPointsMulEquiv t').ofConv.toRingHom from DFunLike.congr_fun h z
  apply MonoidAlgebra.ringHom_ext <;> intro v <;>
    simp only [α, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single, map_one,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingEquiv.coe_toRingHom]
  · have scalar (x : k) :
        algebraMap k (MonoidAlgebra k (CoordinateLattice.{u} r)) x =
          MonoidAlgebra.single 1 x := by
      rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
    simp only [← scalar, AlgHom.commutes, hf, RingEquiv.apply_symm_apply]
  · obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [M.torusPointsMulEquiv_apply_single, M.torusPointsMulEquiv_apply_single, ht]
    simp only [s, MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      toAdd_ofAdd, LinearMap.toAddMonoidHom_coe]

end

variable [IsDomain k] (M : T.RootModel B b) (M' : T'.RootModel B' b')
  (e : X →ₗ[ℤ] X') (σ : k ≃+* k)

/-- It suffices to check compatibility with a change of scalars and characters
between two split tori on points over the original domain, provided it has
infinitely many units. The two character lattices may have different ranks. -/
theorem torusPoints_apply_of_semilinear [Infinite kˣ] (x : H') (y : H)
    (h : ∀ s : Multiplicative X' →* kˣ, ∃ s' : Multiplicative X →* kˣ,
      (∀ i : X, (s' (.ofAdd i) : k) = σ (s (.ofAdd (e i)))) ∧
      σ ((M'.torusPoints s).ofConv x) = (M.torusPoints s').ofConv y)
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X' →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i)))) :
    f ((M'.torusPoints t).ofConv x) = (M.torusPoints t').ofConv y := by
  have he : T'.coordinateMap.hom x = M.transportCoordinates M' e σ (T.coordinateMap.hom y) := by
    apply MonoidAlgebra.eq_of_forall_algHom_apply_eq_of_projective
      (X := ULift.{u} (Fin r') →₀ ℤ) (R := k) (A := k)
    intro g
    obtain ⟨s, hs⟩ := M'.torusPointsMulEquiv.surjective (toConv g)
    have hg : (M'.torusPointsMulEquiv s).ofConv = g := congrArg ofConv hs
    obtain ⟨s', ht', hxy⟩ := h s
    rw [M'.torusPoints_apply, M.torusPoints_apply] at hxy
    rw [← hg]
    apply σ.injective
    exact hxy.trans (M.eval_transportCoordinates M' e σ σ.toRingHom
      (by simp) s s' ht' _).symm
  rw [M'.torusPoints_apply, M.torusPoints_apply, he]
  exact M.eval_transportCoordinates M' e σ f hf t t' ht _

end TauCeti.SplitMaximalTorus.RootModel
