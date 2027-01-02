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
may act on coefficients by an endomorphism with infinite image on units. We test compatibility
of regular functions with this change of scalars and a map of character lattices.
An identity on compatible `k`-points then holds on compatible points over all such algebras.
-/

public section

open WithConv MonoidAlgebra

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

-- Changing the coefficients and the values of the characters changes the evaluation by f.
private theorem lift_mapRingHom_of_semilinear {G k k' R S : Type*} [Monoid G]
    [CommSemiring k] [CommSemiring k'] [Semiring R] [Semiring S] [Algebra k R] [Algebra k' S]
    (σ : k →+* k') (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k' S (σ z))
    (χ : G →* R) (z : MonoidAlgebra k G) :
    lift k' S G (f.toMonoidHom.comp χ) (mapRingHom G σ z) = f (lift k R G χ z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g a =>
    rw [mapRingHom_single, lift_single, lift_single, Algebra.smul_def, Algebra.smul_def,
      map_mul, hf]
    rfl

private theorem lift_torusHom_of_semilinear [ConnectedSpace (PrimeSpectrum k)]
    (M : T.RootModel B b) (M' : T'.RootModel B' b') (e : X →ₗ[ℤ] X')
    (f : R →+* S) (t : Multiplicative X' →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i))))
    (χ : CoordinateLattice.{u} r' →* R)
    (hχ : lift k R _ χ = (M'.torusPointsMulEquiv t).ofConv)
    (z : MonoidAlgebra k (CoordinateLattice.{u} r)) :
    lift k S _ (f.toMonoidHom.comp χ) ((M.torusHom M' e).hom z) =
      (M.torusPointsMulEquiv t').ofConv z := by
  let v := (Units.map f.toMonoidHom).comp t
  have hv : lift k S _ (f.toMonoidHom.comp χ) = (M'.torusPointsMulEquiv v).ofConv := by
    apply (lift k S _).symm.injective
    rw [Equiv.symm_apply_apply]
    refine MonoidHom.ext fun i ↦ ?_
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective i
    rw [lift_symm_apply, M'.torusPointsMulEquiv_apply_single, MonoidHom.comp_apply,
      ← MonoidAlgebra.lift_of (R := k) χ, hχ, of_apply, M'.torusPointsMulEquiv_apply_single]
    rfl
  have hv' : v.comp e.toAddMonoidHom.toMultiplicative = t' :=
    MonoidHom.ext fun i ↦ Units.ext (ht i.toAdd).symm
  rw [hv, M.torusPointsMulEquiv_apply_hom_torusHom M' e v, hv']

variable [IsDomain k] (M : T.RootModel B b) (M' : T'.RootModel B' b')
  (e : X →ₗ[ℤ] X') (σ : k →+* k)

/-- It suffices to check compatibility with a change of scalars and characters
between two split tori on points over the original domain if the scalar map has
infinite image on units. In particular the scalar map can be any injective endomorphism
of a domain with infinitely many units. The character lattices may have different ranks. -/
theorem torusPoints_apply_of_semilinear
    (hσ : Set.Infinite (Set.range (Units.map σ.toMonoidHom))) (x : H') (y : H)
    (h : ∀ s : Multiplicative X' →* kˣ, ∃ s' : Multiplicative X →* kˣ,
      (∀ i : X, (s' (.ofAdd i) : k) = σ (s (.ofAdd (e i)))) ∧
      σ ((M'.torusPoints s).ofConv x) = (M.torusPoints s').ofConv y)
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X' →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i)))) :
    f ((M'.torusPoints t).ofConv x) = (M.torusPoints t').ofConv y := by
  have he : mapRingHom _ σ (T'.coordinateMap.hom x) = (M.torusHom M' e).hom
      (T.coordinateMap.hom y) := by
    refine eq_of_forall_lift_comp_eq_of_projective (X := ULift.{u} (Fin r') →₀ ℤ)
      σ.toMonoidHom hσ fun χ ↦ ?_
    obtain ⟨s, hs⟩ := M'.torusPointsMulEquiv.surjective (toConv (lift k k _ χ))
    have hχ : lift k k _ χ = (M'.torusPointsMulEquiv s).ofConv := congrArg ofConv hs.symm
    obtain ⟨s', ht', hxy⟩ := h s
    rw [lift_mapRingHom_of_semilinear σ σ (by simp), hχ,
      M.lift_torusHom_of_semilinear M' e σ s s' ht' χ hχ]
    rwa [M'.torusPoints_apply, M.torusPoints_apply] at hxy
  obtain ⟨χ, hχ⟩ := (lift k R _).surjective (M'.torusPointsMulEquiv t).ofConv
  rw [M'.torusPoints_apply, M.torusPoints_apply, ← hχ,
    ← lift_mapRingHom_of_semilinear σ f hf, he]
  exact M.lift_torusHom_of_semilinear M' e f t t' ht χ hχ _

end TauCeti.SplitMaximalTorus.RootModel
