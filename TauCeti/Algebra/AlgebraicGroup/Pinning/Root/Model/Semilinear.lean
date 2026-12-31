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
with this change of scalars and a linear map of character lattices on the `k`-points of a split
torus. The resulting identity holds for compatible points over all such algebras.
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
  {R S : Type*} [CommSemiring R] [CommSemiring S] [iR : Algebra k R] [iS : Algebra k S]

private abbrev CoordinateLattice (r : ℕ) := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)

section

variable [ConnectedSpace (PrimeSpectrum k)]
  (M : T.RootModel B b) (e : X →ₗ[ℤ] X) (σ : k ≃+* k)

-- Pulling back along the map of lattices also pulls back coefficients by the inverse of σ.
private noncomputable def transportCoordinates :
    MonoidAlgebra k (CoordinateLattice.{u} r) →+* MonoidAlgebra k (CoordinateLattice.{u} r) :=
  let d := M.characterEquiv.toLinearMap ∘ₗ e ∘ₗ M.characterEquiv.symm.toLinearMap
  (MonoidAlgebra.mapDomainRingHom k d.toAddMonoidHom.toMultiplicative).comp
    (MonoidAlgebra.mapRingHom (CoordinateLattice.{u} r) σ.symm.toRingHom)

private theorem eval_transportCoordinates
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i))))
    (z : MonoidAlgebra k (CoordinateLattice.{u} r)) :
    f ((M.torusPointsMulEquiv t).ofConv (M.transportCoordinates e σ z)) =
      (M.torusPointsMulEquiv t').ofConv z := by
  suffices h : (f.comp (M.torusPointsMulEquiv t).ofConv.toRingHom).comp
      (M.transportCoordinates e σ) = (M.torusPointsMulEquiv t').ofConv.toRingHom from
    DFunLike.congr_fun h z
  apply MonoidAlgebra.ringHom_ext <;> intro v <;>
    simp only [transportCoordinates, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_one,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingEquiv.coe_toRingHom]
  · have scalar (x : k) :
        algebraMap k (MonoidAlgebra k (CoordinateLattice.{u} r)) x =
          MonoidAlgebra.single 1 x := by
      rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
    simp only [← scalar, AlgHom.commutes, hf, RingEquiv.apply_symm_apply]
  · have h := M.pointsMulEquiv_torusPointsMulEquiv t
      (M.characterEquiv (e (M.characterEquiv.symm v.toAdd)))
    rw [LinearEquiv.symm_apply_apply] at h
    simpa only [DiagonalizableGroup.pointsMulEquiv_apply,
      DiagonalizableGroup.charOfPoint_apply_coe, AddMonoidHom.toMultiplicative_apply_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ofAdd_toAdd] using
      (congrArg (fun u : Rˣ ↦ f u) h).trans
        ((ht _).symm.trans
          (congrArg Units.val (M.pointsMulEquiv_torusPointsMulEquiv t' v.toAdd).symm))

end

variable [IsDomain k] (M : T.RootModel B b) (e : X →ₗ[ℤ] X) (σ : k ≃+* k)

/-- It suffices to check compatibility with a change of scalars and characters
on points over the original domain, provided it has infinitely many units. -/
theorem torusPoints_apply_of_semilinear [Infinite kˣ] (x y : H)
    (h : ∀ s : Multiplicative X →* kˣ, ∃ s' : Multiplicative X →* kˣ,
      (∀ i : X, (s' (.ofAdd i) : k) = σ (s (.ofAdd (e i)))) ∧
      σ ((M.torusPoints s).ofConv x) = (M.torusPoints s').ofConv y)
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i)))) :
    f ((M.torusPoints t).ofConv x) = (M.torusPoints t').ofConv y := by
  have he : T.coordinateMap.hom x = M.transportCoordinates e σ (T.coordinateMap.hom y) := by
    apply MonoidAlgebra.eq_of_forall_algHom_apply_eq_of_projective
      (X := ULift.{u} (Fin r) →₀ ℤ) (R := k) (A := k)
    intro g
    obtain ⟨s, hs⟩ := M.torusPointsMulEquiv.surjective (toConv g)
    have hg : (M.torusPointsMulEquiv s).ofConv = g := congrArg ofConv hs
    obtain ⟨s', ht', hxy⟩ := h s
    rw [M.torusPoints_apply, M.torusPoints_apply] at hxy
    rw [← hg]
    apply σ.injective
    exact hxy.trans (M.eval_transportCoordinates e σ σ.toRingHom (fun _ ↦ rfl) s s' ht' _).symm
  rw [M.torusPoints_apply, M.torusPoints_apply, he]
  exact M.eval_transportCoordinates e σ f hf t t' ht _

end TauCeti.SplitMaximalTorus.RootModel
