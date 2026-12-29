/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Specialization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Symplectic.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Symplectic.Specialization
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RatFunc

/-!
# Symplectic isomorphisms of torsion of elliptic curves over `K(T)` and their specializations

Let `E` be an elliptic curve over a field `K` and `W` an elliptic curve over the rational function
field `K(T)`, and suppose that `W[N]` is isomorphic to `E[N]` over `K(T)`, by an isomorphism that
commutes with the Galois action and preserves the Weil pairing, for `N` invertible in `K`. This
file shows that the same holds, over `K`, for `E` and the specialization `W_t` of `W` at every
`t ∈ K` where `W` has good reduction, in particular at all but finitely many `t`: the constant
curve `E` over `K(T)` specializes to `E` at every `t`.

Over a Hilbertian field this can be combined with the specialization of Galois images
(`WeierstrassCurve.exists_hilbertSet_diff_subset_forall_specialLinearGroup`). If moreover the mod
`n` image of `W` contains the endomorphisms of determinant one and the j-invariant of `W` is not
constant, there are infinitely many j-invariants of elliptic curves `E'` over `K` with
`E'[N] ≃ E[N]` symplectically and with mod `n` image containing `SL₂(ZMod n)`. This is the last
step of the argument of Freitas, Le Hung and Siksek that switches from the prime `5` to the prime
`3`, with `N = 5` and `n = 3`, for which `W` is the universal curve over the twist of the modular
curve of level `5` attached to `E[5]`.

## Main results

* `WeierstrassCurve.SymplecticTorsionEquiv.nonempty_integralModel_map_regularEval` and
  `WeierstrassCurve.SymplecticTorsionEquiv.eventually_nonempty_integralModel_map_regularEval`: a
  symplectic isomorphism `E[N] ≃ W[N]` over `K(T)` gives one `E[N] ≃ W_t[N]` over `K` at every `t`
  of good reduction, and so at all but finitely many `t`.
* `TauCeti.IsHilbertian.infinite_setOf_j_symplecticTorsionEquiv`: infinitely many j-invariants of
  curves with prescribed symplectic `N`-torsion and special linear mod `n` image.

## References

* N. Freitas, B. V. Le Hung and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), Lemma 6.1 and its proof.
* J.-P. Serre, *Topics in Galois Theory*, Jones and Bartlett 1992, §3.3.
-/

public section

open Polynomial TauCeti TauCeti.RationalSpecialization
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {K : Type*} [Field K] {E : WeierstrassCurve K} [E.IsElliptic]
  {W : WeierstrassCurve (RatFunc K)} [W.IsElliptic]
  {L : Type*} [Field L] [DecidableEq L] [Algebra (RatFunc K) L] [Normal (RatFunc K) L]
  [IsSepClosed L] {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra K Ω] [IsSepClosed Ω]
  {N : ℕ} [NeZero N] {hL : (N : L) ≠ 0}

/-- **Symplectic isomorphisms with a constant curve survive specialization at `T = t`.** Let `E`
be an elliptic curve over `K` and `W` one over `K(T)`, with an equation regular at `T = t` whose
value `W_t` at `t` is elliptic. A symplectic isomorphism `E[N] ≃ W[N]` over `K(T)` gives one
`E[N] ≃ W_t[N]` over `K`. -/
theorem SymplecticTorsionEquiv.nonempty_integralModel_map_regularEval
    (α : SymplecticTorsionEquiv (E.baseChange (RatFunc K)) W N hL) (hΩ : (N : Ω) ≠ 0) (t : K)
    [IsIntegral (regularSubring t) W]
    [((integralModel (regularSubring t) W).map (regularEval t)).IsElliptic] :
    Nonempty (SymplecticTorsionEquiv E
      ((integralModel (regularSubring t) W).map (regularEval t)) N hΩ) := by
  refine α.nonempty_of_map_integralModel_eq (regularEval_surjective t) ?_ rfl hΩ
  rw [integralModel_baseChange_eq_map, map_map]
  convert E.map_id
  ext a
  simp

/-- **Symplectic isomorphisms with a constant curve survive almost every specialization.** Let `E`
be an elliptic curve over `K` and `W` one over `K(T)`. If there is a symplectic isomorphism
`E[N] ≃ W[N]` over `K(T)`, then for all but finitely many `t ∈ K` the curve `W` has an equation
regular at `T = t` whose value `W_t` at `t` is elliptic, with a symplectic isomorphism
`E[N] ≃ W_t[N]` over `K`. -/
theorem SymplecticTorsionEquiv.eventually_nonempty_integralModel_map_regularEval
    (α : SymplecticTorsionEquiv (E.baseChange (RatFunc K)) W N hL) (hΩ : (N : Ω) ≠ 0) :
    ∀ᶠ t : K in Filter.cofinite, ∃ (_ : IsIntegral (regularSubring t) W)
      (_ : ((integralModel (regularSubring t) W).map (regularEval t)).IsElliptic),
      Nonempty (SymplecticTorsionEquiv E
        ((integralModel (regularSubring t) W).map (regularEval t)) N hΩ) :=
  W.eventually_isElliptic_integralModel_map_regularEval.mono fun t ⟨hI, hE⟩ ↦
    ⟨hI, hE, α.nonempty_integralModel_map_regularEval hΩ t⟩

/-- **Special linear mod `n` image over a separably closed field.** Let `Ω` be a separably closed
normal extension of `K`. If in every basis of `C[n]` over an algebraic closure `Ω'` of `Ω` every
matrix of `SL₂(ZMod n)` is the matrix of some `τ ∈ Gal(Ω'/K)`, the same holds over `Ω`: the
`n`-torsion is the same over the two fields, and `τ` restricts to `Ω`. -/
private theorem forall_specialLinearGroup_of_algebraicClosure [Normal K Ω] {C : WeierstrassCurve K}
    [C.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) [DecidableEq (AlgebraicClosure Ω)]
    (H : ∀ (b : Module.Basis (Fin 2) (ZMod n)
        (AddSubgroup.torsionBy (C⁄(AlgebraicClosure Ω)).toAffine.Point (n : ℤ)))
      (h : Matrix.SpecialLinearGroup (Fin 2) (ZMod n)),
      ∃ τ : AlgebraicClosure Ω ≃ₐ[K] AlgebraicClosure Ω, ∀ P,
        b.equivFun (C.torsionGaloisRepresentation (AlgebraicClosure Ω) n τ P) =
          (h : Matrix (Fin 2) (Fin 2) (ZMod n)).mulVec (b.equivFun P))
    (b : Module.Basis (Fin 2) (ZMod n) (AddSubgroup.torsionBy (C⁄Ω).toAffine.Point (n : ℤ)))
    (h : Matrix.SpecialLinearGroup (Fin 2) (ZMod n)) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ P, b.equivFun (C.torsionGaloisRepresentation Ω n σ P) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod n)).mulVec (b.equivFun P) := by
  let φ := IsScalarTower.toAlgHom K Ω (AlgebraicClosure Ω)
  have hnΩ : ((n : ℤ) : Ω) ≠ 0 := by
    rwa [Int.cast_natCast, ← map_natCast (algebraMap K Ω), _root_.map_ne_zero]
  let e := LinearEquiv.ofBijective ((C.torsionBaseChange φ n).toZModLinearMap n)
    (C.torsionBaseChange_bijective φ hnΩ)
  have hcoe (P) : (e P : (C⁄(AlgebraicClosure Ω)).toAffine.Point) = Affine.Point.map φ P :=
    C.coe_torsionBaseChange_apply φ n P
  obtain ⟨τ, hτ⟩ := H (b.map e) h
  refine ⟨τ.restrictNormal Ω, fun P ↦ ?_⟩
  have he : e (C.torsionGaloisRepresentation Ω n (τ.restrictNormal Ω) P) =
      C.torsionGaloisRepresentation (AlgebraicClosure Ω) n τ (e P) := by
    refine Subtype.ext ?_
    rw [hcoe, coe_torsionGaloisRepresentation_apply, coe_torsionGaloisRepresentation_apply, hcoe,
      Affine.Point.map_map, Affine.Point.map_map]
    have hτφ : φ.comp (τ.restrictNormal Ω).toAlgHom = τ.toAlgHom.comp φ :=
      AlgHom.ext (τ.restrictNormal_commutes Ω)
    rw [hτφ]
  simpa [← he] using hτ (e P)

end WeierstrassCurve

namespace TauCeti.IsHilbertian

open WeierstrassCurve

variable {K : Type*} [Field K] {E : WeierstrassCurve K} [E.IsElliptic]
  {W : WeierstrassCurve (RatFunc K)} [W.IsElliptic]
  {L : Type*} [Field L] [DecidableEq L] [Algebra (RatFunc K) L] [Normal (RatFunc K) L]
  [IsSepClosed L] {Ω : Type*} [Field Ω] [DecidableEq Ω] [Algebra K Ω] [IsSepClosed Ω]
  [Normal K Ω]

/-- **Infinitely many j-invariants with prescribed symplectic `N`-torsion and special linear mod
`n` image.** Let `K` be a Hilbertian field and `E` an elliptic curve over `K`. Let `W` be an
elliptic curve over `K(T)` with nonconstant j-invariant, with a symplectic isomorphism
`E[N] ≃ W[N]` over `K(T)`, and such that the image of Galois on `W[n]` contains every endomorphism
of determinant one, for `N` and `n` invertible in `K`. Then infinitely many `j ∈ K` are
j-invariants of elliptic curves `E'` over `K` with a symplectic isomorphism `E[N] ≃ E'[N]` and such
that in every basis of `E'[n]` over `ZMod n` every matrix of `SL₂(ZMod n)` is the matrix of some
`σ ∈ Gal(Ω/K)`, for `Ω` a separably closed normal extension of `K`. -/
theorem infinite_setOf_j_symplecticTorsionEquiv (hK : IsHilbertian K)
    (hj : W.j ∉ Set.range (algebraMap K (RatFunc K))) {N : ℕ} [NeZero N] {hL : (N : L) ≠ 0}
    (α : SymplecticTorsionEquiv (E.baseChange (RatFunc K)) W N hL) (hΩ : (N : Ω) ≠ 0)
    {n : ℕ} [DecidableEq (W.divisionField n)] (hn : (n : K) ≠ 0)
    (hSL : {u : Module.End (ZMod n) (AddSubgroup.torsionBy
        (W⁄(W.divisionField n)).toAffine.Point (n : ℤ)) | LinearMap.det u = 1} ⊆
      Set.range (W.torsionGaloisRepresentation (W.divisionField n) n)) :
    {j : K | ∃ (E' : WeierstrassCurve K) (_ : E'.IsElliptic), E'.j = j ∧
      Nonempty (SymplecticTorsionEquiv E E' N hΩ) ∧
      ∀ (b : Module.Basis (Fin 2) (ZMod n)
          (AddSubgroup.torsionBy (E'⁄Ω).toAffine.Point (n : ℤ)))
        (h : Matrix.SpecialLinearGroup (Fin 2) (ZMod n)), ∃ σ : Ω ≃ₐ[K] Ω, ∀ P,
          b.equivFun (E'.torsionGaloisRepresentation Ω n σ P) =
            (h : Matrix (Fin 2) (Fin 2) (ZMod n)).mulVec (b.equivFun P)}.Infinite := by
  classical
  have : Algebra.IsAlgebraic K (AlgebraicClosure Ω) := .trans K Ω _
  have : IsAlgClosure K (AlgebraicClosure Ω) := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, A, hg, hgs, hA, hsub⟩ :=
    W.exists_hilbertSet_diff_subset_forall_specialLinearGroup (Ω := AlgebraicClosure Ω) hn hSL
  have hH := hK.infinite_hilbertSet (s := {g}) (by simpa using ⟨hg, hgs⟩)
  rw [Finset.coe_singleton] at hH
  refine (W.j.infinite_image_eval hj (hH.sdiff hA)).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨_, hE, hSL'⟩ := hsub ht
  exact ⟨_, hE, W.j_integralModel_map_regularEval,
    α.nonempty_integralModel_map_regularEval hΩ t,
    forall_specialLinearGroup_of_algebraicClosure hn hSL'⟩

end TauCeti.IsHilbertian
