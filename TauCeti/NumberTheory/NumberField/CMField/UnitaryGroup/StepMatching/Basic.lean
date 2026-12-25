/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.Step.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Polynomial
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Matched places and norm roots on one side for a step

Let `E' / E` be a step of CM fields with character `μ` (`TauCeti.NumberField.IsCMField.IsStep`),
of prime degree `p`, and `σ ∈ Gal(E' / E)`. This file defines matched places and matching pairs
above a set of places, and shows that a polynomial which is `1` away from the places above a set
`T` of places of `E`, and whose twisted norm is `X` at the places above `T`, is a norm root. These
are used to build Hecke-stable sets of matching pairs
(`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StepMatching.Pairs`).

A finite place `w` of `E` is *matched* if `μ` is trivial on `E_wˣ` and every place `u` of `E'`
above `w` has the absolute norm of `w` and is moved by every `σ ≠ 1`. For a set `S` of finite places
of `E`, `placesAboveConj E E' S` is the set of places of `E'` above `S` or above the conjugate of
a place of `S`, and a pair `(f, φ)` of functions on the finite adelic unitary groups over `E` and
`E'` is *matching above `S`* at level `K` if it is a matching pair (`Matrix.IsMatchingPair`) for
`σ`, the degree `[E' : E]`, the indicator of `placesAboveConj E E' S`, the ideles of `E'` whose norm
`μ` kills, and base change.

Norm roots on one side: let `T` be a set of places of `E` at which `μ` is trivial on the local
units, containing no place together with its conjugate, and `z` a polynomial over the finite adeles
of `E'` that is `1` at every place not above `T`, and whose twisted norm along `σ` with `p` factors
is `X` modulo `P` at every place above `T`. Then `z` is a norm root for `P` (`Matrix.IsNormRoot`),
and every root quotient of `1_B · z` at `γ`, with `B = placesAboveConj E E' T`, has component
`z_u(γ_u)` at the places `u` above `T`.

## Main definitions

* `TauCeti.NumberField.IsCMField.IsMatchedPlace`: matched places.
* `TauCeti.NumberField.IsCMField.placesAboveConj`: the places of `E'` above `S` and its conjugate.
* `TauCeti.NumberField.IsCMField.IsMatchingPairAbove`: matching pairs above `S` at level `K`.

## Main results

* `TauCeti.NumberField.IsCMField.IsMatchingPairAbove.invariant`: in a matching pair above `S` at
  level `K`, `φ` is invariant under twisted conjugation by `K`.
* `TauCeti.NumberField.IsCMField.IsStep.isNormRoot_of_one_side`: norm roots on one side.
* `TauCeti.NumberField.IsCMField.map_proj_twistedNorm_eq_one`: a polynomial that is `1` away from
  the places above `T` has twisted norm `1` there.
* `TauCeti.NumberField.IsCMField.aeval_twistedNorm_eq_of_one_side`: the twisted norm `N` of `z`
  takes the value `1 + e • (γ - 1)` at `γ`, for `e` the indicator of the places above `T`.

## References

Adapted from `New.IsMatched`, `New.placesAbove`, `New.IsMatchingPairAbove` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` and `New.IsStep.isNormRoot_of_one_side`
in `src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the root
quotients in the second clause of `isNormRoot_of_one_side` are unitary; here they are any matrices.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Pointwise
open Polynomial

namespace TauCeti.NumberField.IsCMField

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {M : Type*} [CommGroup M]

variable (E') in
/-- A finite place `w` of `E` is **matched** for the step `E' / E` with character `μ` if `μ` is
trivial on the finite ideles concentrated at `w`, and every place `u` of `E'` above `w` has the
same absolute norm as `w` and is moved by every `σ ≠ 1` in `Gal(E' / E)`. -/
def IsMatchedPlace (μ : (𝔸ᶠ[E])ˣ →* M) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  (∀ x : (w.adicCompletion E)ˣ, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1) ∧
  ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) = w →
    Ideal.absNorm u.asIdeal = Ideal.absNorm w.asIdeal ∧
      ∀ σ : E' ≃ₐ[E] E', σ ≠ 1 → σ • u ≠ u

omit [IsCMField E] [IsCMField E'] in
/-- The defining conditions of a matched place. -/
theorem isMatchedPlace_iff {μ : (𝔸ᶠ[E])ˣ →* M} {w : HeightOneSpectrum (𝓞 E)} :
    IsMatchedPlace E' μ w ↔
      (∀ x : (w.adicCompletion E)ˣ, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1) ∧
      ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) = w →
        Ideal.absNorm u.asIdeal = Ideal.absNorm w.asIdeal ∧
          ∀ σ : E' ≃ₐ[E] E', σ ≠ 1 → σ • u ≠ u :=
  Iff.rfl

variable (E E') in
/-- The finite places of `E'` above a place of `S` or above the conjugate of a place of `S`. -/
def placesAboveConj (S : Set (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E')) :=
  primesAbove (𝓞 E) (𝓞 E') (S ∪ conjPlace ⁻¹' S)

omit [NumberField E'] [IsCMField E'] in
/-- A place of `E'` lies in `placesAboveConj E E' S` when the place below it, or its conjugate, lies
in `S`. -/
@[simp]
theorem mem_placesAboveConj_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    {u : HeightOneSpectrum (𝓞 E')} :
    u ∈ placesAboveConj E E' S ↔ u.under (𝓞 E) ∈ S ∨ (u.under (𝓞 E)).conjPlace ∈ S := by
  rw [placesAboveConj, mem_primesAbove_iff, Set.mem_union, Set.mem_preimage]

/-- The places above `T` and its conjugate are the places above `T` and their conjugates. -/
theorem placesAboveConj_eq_union_preimage (T : Set (HeightOneSpectrum (𝓞 E))) :
    placesAboveConj E E' T =
      primesAbove (𝓞 E) (𝓞 E') T ∪ conjPlace ⁻¹' primesAbove (𝓞 E) (𝓞 E') T := by
  ext u
  simp [mem_placesAboveConj_iff]

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [Zero V]

/-- `f` on `G_f(E)` and `φ` on `G_f(E')` form a **matching pair above** `S` at level `K`, for `σ`
and `μ`: the matching pair condition `Matrix.IsMatchingPair` for the action of `σ` on the finite
adeles of `E'`, the length `[E' : E]`, the idempotent of the places above `S` and their
conjugates, the finite ideles of `E'` whose norm `μ` kills, and base change `G_f(E) → G_f(E')`.
The unitary groups are identified with `unitary (Matrix n n _)` by `unitarySubgroupUnitsEquiv`. -/
def IsMatchingPairAbove (σ : E' ≃ₐ[E] E') (μ : (𝔸ᶠ[E])ˣ →* M) (S : Set (HeightOneSpectrum (𝓞 E)))
    (K : Subgroup (finiteAdelicUnitaryGroup E' n)) (f : finiteAdelicUnitaryGroup E n → V)
    (φ : finiteAdelicUnitaryGroup E' n → V) : Prop :=
  Matrix.IsMatchingPair (σ := (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']))
    (RingEquiv.finiteAdeleEquiv_star σ.toRingEquiv) (Module.finrank E E')
    (FiniteAdeleRing.indicatorOne (placesAboveConj E E' S)) (kerCompNorm E E' μ)
    (fun g ↦ unitarySubgroupUnitsEquiv (finiteAdelicUnitaryGroup.baseChange E E' n g))
    (K.map unitarySubgroupUnitsEquiv.toMonoidHom) f (φ ∘ unitarySubgroupUnitsEquiv.symm)

/-- The defining condition of a matching pair above `S`. -/
theorem isMatchingPairAbove_iff {σ : E' ≃ₐ[E] E'} {μ : (𝔸ᶠ[E])ˣ →* M}
    {S : Set (HeightOneSpectrum (𝓞 E))} {K : Subgroup (finiteAdelicUnitaryGroup E' n)}
    {f : finiteAdelicUnitaryGroup E n → V} {φ : finiteAdelicUnitaryGroup E' n → V} :
    IsMatchingPairAbove σ μ S K f φ ↔
      Matrix.IsMatchingPair (σ := (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']))
        (RingEquiv.finiteAdeleEquiv_star σ.toRingEquiv) (Module.finrank E E')
        (FiniteAdeleRing.indicatorOne (placesAboveConj E E' S)) (kerCompNorm E E' μ)
        (fun g ↦ unitarySubgroupUnitsEquiv (finiteAdelicUnitaryGroup.baseChange E E' n g))
        (K.map unitarySubgroupUnitsEquiv.toMonoidHom) f (φ ∘ unitarySubgroupUnitsEquiv.symm) :=
  Iff.rfl

/-- In a matching pair above `S` at level `K`, `φ` is invariant under the twisted conjugation
`δ ↦ k⁻¹ * δ * σ(k)` by `k ∈ K`. -/
theorem IsMatchingPairAbove.invariant {σ : E' ≃ₐ[E] E'} {μ : (𝔸ᶠ[E])ˣ →* M}
    {S : Set (HeightOneSpectrum (𝓞 E))} {K : Subgroup (finiteAdelicUnitaryGroup E' n)}
    {f : finiteAdelicUnitaryGroup E n → V} {φ : finiteAdelicUnitaryGroup E' n → V}
    (h : IsMatchingPairAbove σ μ S K f φ) {k : finiteAdelicUnitaryGroup E' n} (hk : k ∈ K)
    (δ : finiteAdelicUnitaryGroup E' n) :
    φ (k⁻¹ * δ * finiteAdelicUnitaryGroup.galoisAction E n σ k) = φ δ := by
  have := (isMatchingPairAbove_iff.1 h).invariant ⟨k, hk, rfl⟩ (unitarySubgroupUnitsEquiv δ)
  simpa only [MulEquiv.coe_toMonoidHom, Function.comp_apply,
    ← finiteAdelicUnitaryGroup.unitarySubgroupUnitsEquiv_galoisAction, ← map_inv, ← map_mul,
    MulEquiv.symm_apply_apply] using this

section NormRoot

omit [NumberField E] [IsCMField E] [IsCMField E'] in
/-- If a polynomial `z` over the finite adeles of `E'` is `1` at every place not above `T`, so is
its twisted norm along `σ ∈ Gal(E'/E)`. -/
theorem map_proj_twistedNorm_eq_one (σ : E' ≃ₐ[E] E') {T : Set (HeightOneSpectrum (𝓞 E))}
    {z : (𝔸ᶠ[E'])[X]} (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1) (p : ℕ) {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.under (𝓞 E) ∉ T) :
    (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
      𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z).map
        (FiniteAdeleRing.proj E' u).toRingHom = 1 := by
  set ρ : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'] := (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])
  -- the polynomials that are `1` at the places not above `T`
  let H : Submonoid (𝔸ᶠ[E'])[X] :=
    { carrier := {q | ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
        q.map (FiniteAdeleRing.proj E' u).toRingHom = 1}
      one_mem' := fun _ _ ↦ Polynomial.map_one _
      mul_mem' := fun ha hb u hu ↦ by rw [Polynomial.map_mul, ha u hu, hb u hu, one_mul] }
  -- transport along `σ` fixes the indicator of the places not above `T`
  have hρf : ρ (FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') Tᶜ)) =
      FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') Tᶜ) :=
    finiteAdeleEquiv_indicatorOne_primesAbove σ Tᶜ
  have hmemH {q : (𝔸ᶠ[E'])[X]} : q ∈ H ↔
      FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') Tᶜ) • q =
        FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') Tᶜ) • 1 := by
    rw [FiniteAdeleRing.polynomial_indicatorOne_smul_eq_iff]
    simp only [H, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, mem_primesAbove_iff,
      Set.mem_compl_iff, Polynomial.map_one]
  have hstab : ∀ q ∈ H, (mapRingHom ρ : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) q ∈ H := by
    intro q hq
    simp only [MonoidHom.coe_ofClass, coe_mapRingHom]
    rw [hmemH, ← hρf, ← Polynomial.map_smul, hmemH.1 hq, Polynomial.map_smul, Polynomial.map_one]
  exact MonoidHom.twistedNorm_mem _ hstab hz p u hu

omit [NumberField E] [IsCMField E] [IsCMField E'] in
/-- Let `z` be `1` at every place of `E'` not above `T`, with twisted norm `N` along `σ` congruent
to `X` modulo `P` at every place above `T`. Then at every matrix `γ` with characteristic polynomial
`P`, `N(γ) = 1 + e • (γ - 1)`, where `e` is the indicator of the places above `T`. -/
theorem aeval_twistedNorm_eq_of_one_side (σ : E' ≃ₐ[E] E') {T : Set (HeightOneSpectrum (𝓞 E))}
    {p : ℕ} {P z : (𝔸ᶠ[E'])[X]}
    (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1)
    (hP : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ T →
      P.map (FiniteAdeleRing.proj E' u).toRingHom ∣
        (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
          𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z).map
            (FiniteAdeleRing.proj E' u).toRingHom - X)
    {γ : Matrix n n 𝔸ᶠ[E']} (hγ : γ.charpoly = P) :
    aeval γ (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
        𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z) =
      1 + FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') T) • (γ - 1) := by
  classical
  -- compare the components at each place `u`: above `T`, `N(γ)` is `γ` by Cayley-Hamilton
  refine FiniteAdeleRing.matrix_ext_mapMatrix fun u ↦ ?_
  rw [FiniteAdeleRing.mapMatrix_proj_aeval,
    FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul, mem_primesAbove_iff]
  split_ifs with hu
  · obtain ⟨q, hq⟩ := hP u hu
    rw [sub_eq_iff_eq_add.1 hq, map_add, map_mul, aeval_X, ← hγ, RingHom.mapMatrix_apply,
      ← Matrix.charpoly_map, Matrix.aeval_self_charpoly, zero_mul, zero_add]
  · rw [map_proj_twistedNorm_eq_one σ hz p hu, map_one]

omit [IsCMField E'] in
/-- Let `E'/E` be a step for `μ`, `T` a set of places of `E` at which `μ` is trivial on the local
units, and `z` a polynomial over the finite adeles of `E'` that is `1` at every place not above `T`
and coprime to `P`. Then at every square matrix root `B` of `P`, the determinant of `z(B)` is a
finite idele whose norm `μ` kills. -/
private theorem IsStep.exists_mem_kerCompNorm_eq_det_aeval {μ : (𝔸ᶠ[E])ˣ →* M} [IsStep E E' μ]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hμ : ∀ w ∈ T, ∀ x, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1) {P z : (𝔸ᶠ[E'])[X]}
    (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1)
    (hPz : IsCoprime P z) {k : ℕ} {B : Matrix (Fin k) (Fin k) 𝔸ᶠ[E']} (hB : aeval B P = 0) :
    ∃ d ∈ kerCompNorm E E' μ, (d : 𝔸ᶠ[E']) = (aeval B z).det := by
  obtain ⟨c, b, hcb⟩ := hPz
  have h_inv : aeval B b * aeval B z = 1 := by
    simpa [hB] using congrArg (aeval B) hcb
  obtain ⟨d, hd⟩ := Matrix.isUnit_det_of_left_inverse h_inv
  -- `det z(B)` is `1` away from the places above `T`, where `μ ∘ N` kills the local units
  have hX : ∀ v ∈ primesAbove (𝓞 E) (𝓞 E') T, ∀ x,
      FiniteAdeleRing.unitsOfAdicCompletion E' v x ∈ kerCompNorm E E' μ :=
    fun v hv x ↦ unitsOfAdicCompletion_mem_kerCompNorm (hμ _ (by simpa using hv)) x
  have hd1 : ∀ v ∉ primesAbove (𝓞 E) (𝓞 E') T, FiniteAdeleRing.unitsProj E' v d = 1 := by
    intro v hv
    have h : (FiniteAdeleRing.proj E' v).toRingHom (aeval B z).det = 1 := by
      rw [RingHom.map_det, FiniteAdeleRing.mapMatrix_proj_aeval,
        hz v (by simpa using hv), map_one, Matrix.det_one]
    refine Units.ext ?_
    rw [FiniteAdeleRing.coe_unitsProj_apply, hd, Units.val_one]
    simpa using h
  exact ⟨d, FiniteAdeleRing.mem_of_isOpen_of_forall_unitsOfAdicCompletion_mem
    (IsStep.isOpen_kerCompNorm (E := E) (E' := E') (μ := μ)) hX hd1, hd⟩

/-- In the setting of `aeval_twistedNorm_eq_of_one_side`, let `T` contain no place together with
its conjugate. Then for every unitary `γ` with characteristic polynomial `P`, `1 + e • (γ - 1)` is a
root quotient at `γ` of the twisted norm of `z`, where `e` is the indicator of
`placesAboveConj E E' T`. -/
private theorem isRootQuotient_twistedNorm_of_one_side (σ : E' ≃ₐ[E] E')
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : ∀ w ∈ T, w.conjPlace ∉ T) {p : ℕ}
    {P z : (𝔸ᶠ[E'])[X]}
    (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1)
    (hP : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ T →
      P.map (FiniteAdeleRing.proj E' u).toRingHom ∣
        (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
          𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z).map
            (FiniteAdeleRing.proj E' u).toRingHom - X)
    {γ : unitary (Matrix n n 𝔸ᶠ[E'])} (hγ : (γ : Matrix n n 𝔸ᶠ[E']).charpoly = P) :
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
        𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z) (γ : Matrix n n 𝔸ᶠ[E'])
      (1 + FiniteAdeleRing.indicatorOne (K := E') (placesAboveConj E E' T) •
        ((γ : Matrix n n 𝔸ᶠ[E']) - 1)) := by
  classical
  set TA := primesAbove (𝓞 E) (𝓞 E') T with hTA
  have hmemTA {u : HeightOneSpectrum (𝓞 E')} : u ∈ TA ↔ u.under (𝓞 E) ∈ T := by
    rw [hTA, mem_primesAbove_iff]
  have hconjTA {u : HeightOneSpectrum (𝓞 E')} :
      u.conjPlace ∈ TA ↔ (u.under (𝓞 E)).conjPlace ∈ T := by
    rw [hmemTA, under_conjPlace_eq_conjPlace_under]
  have hpa {u : HeightOneSpectrum (𝓞 E')} :
      u ∈ placesAboveConj E E' T ↔ u ∈ TA ∨ u.conjPlace ∈ TA := by
    rw [placesAboveConj_eq_union_preimage, ← hTA, Set.mem_union, Set.mem_preimage]
  set N := MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
    𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z
  have h_norm : aeval (γ : Matrix n n 𝔸ᶠ[E']) N =
      1 + FiniteAdeleRing.indicatorOne (K := E') TA • ((γ : Matrix n n 𝔸ᶠ[E']) - 1) :=
    aeval_twistedNorm_eq_of_one_side σ hz hP hγ
  -- the components of the indicator of `placesAboveConj E E' T`, as a scalar matrix
  have he (u : HeightOneSpectrum (𝓞 E')) :
      (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix (algebraMap 𝔸ᶠ[E'] (Matrix n n 𝔸ᶠ[E'])
        (FiniteAdeleRing.indicatorOne (placesAboveConj E E' T))) =
        if u ∈ placesAboveConj E E' T then 1 else 0 := by
    rw [← RingHom.comp_apply, ← FiniteAdeleRing.algebraMap_comp_proj_eq, RingHom.comp_apply]
    split_ifs with hu <;> simp [hu]
  -- the star of `N(γ)` is `star γ` at the conjugates of the places above `T` and `1` elsewhere
  have h_star : star (aeval (γ : Matrix n n 𝔸ᶠ[E']) N) =
      1 + FiniteAdeleRing.indicatorOne (K := E') (conjPlace ⁻¹' TA) •
        (star (γ : Matrix n n 𝔸ᶠ[E']) - 1) := by
    rw [h_norm, star_add, star_one, star_smul, star_sub, star_one,
      FiniteAdeleRing.star_indicatorOne]
  -- the root quotient condition is checked place by place
  rw [Algebra.smul_def]
  refine IsRootQuotient.one_add_mul_sub_one_of_one_side_eval
    (fun u ↦ (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix)
    (fun _ _ ↦ FiniteAdeleRing.matrix_ext_mapMatrix) (T := TA)
    (conj := HeightOneSpectrum.conjPlace) (fun u hu hcu ↦ hT _ (hmemTA.1 hu) (hconjTA.1 hcu))
    (fun u hu ↦ by simp only [he, hpa.2 hu, ↓reduceIte])
    (fun u hu hcu ↦ by simp only [he, hpa, hu, hcu, or_self, ↓reduceIte])
    (fun u hu ↦ by
      simp only [h_norm, FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul, hu, ↓reduceIte])
    (fun u hu ↦ by
      simp only [h_norm, FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul, hu, ↓reduceIte])
    (fun u hu ↦ by simp only [h_star, FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul,
      Set.mem_preimage, hu, ↓reduceIte])
    (fun u hu ↦ by simp only [h_star, FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul,
      Set.mem_preimage, hu, ↓reduceIte])

/-- Let `z` be `1` at every place of `E'` not above `T`, where `T` contains no place together with
its conjugate. Then every root quotient `a` at `γ` of `e • z`, for `e` the indicator of
`placesAboveConj E E' T`, has component `z_u(γ_u)` at every place `u` above `T`. -/
private theorem map_proj_eq_aeval_of_isRootQuotient_of_one_side {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : ∀ w ∈ T, w.conjPlace ∉ T) {z : (𝔸ᶠ[E'])[X]}
    (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1) {γ a : Matrix n n 𝔸ᶠ[E']}
    (ha : IsRootQuotient (FiniteAdeleRing.indicatorOne (K := E') (placesAboveConj E E' T) • z) γ a)
    {u : HeightOneSpectrum (𝓞 E')} (hu : u.under (𝓞 E) ∈ T) :
    (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix a =
      aeval ((FiniteAdeleRing.proj E' u).toRingHom.mapMatrix γ)
        (z.map (FiniteAdeleRing.proj E' u).toRingHom) := by
  classical
  -- `z(γ)` is `1` off the places above `T`, so its star is `1` off their conjugates
  have hzf : FiniteAdeleRing.indicatorOne (primesAbove (𝓞 E) (𝓞 E') T)ᶜ • z =
      FiniteAdeleRing.indicatorOne (primesAbove (𝓞 E) (𝓞 E') T)ᶜ • 1 :=
    FiniteAdeleRing.polynomial_indicatorOne_smul_eq_iff.2 fun v hv ↦ by
      rw [hz v (by simpa using hv), Polynomial.map_one]
  have hY := congrArg (fun Y ↦ (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix (star Y))
    (show _ • aeval γ z = _ • 1 by rw [← map_smul, hzf, map_smul, map_one])
  simp only [star_smul, star_one, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.mapMatrix_proj_indicatorOne_smul, Set.mem_preimage, Set.mem_compl_iff,
    mem_primesAbove_iff, under_conjPlace_eq_conjPlace_under, hT _ hu, not_false_eq_true,
    ↓reduceIte, map_one] at hY
  -- so at `u` the factor `star (e • z)(γ)` is `1`, as `z` is `1` at the conjugate of `u`
  have hstar : (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
      (star (aeval γ (FiniteAdeleRing.indicatorOne (K := E') (placesAboveConj E E' T) • z))) =
        1 := by
    rw [map_smul, star_smul, FiniteAdeleRing.star_indicatorOne,
      FiniteAdeleRing.mapMatrix_proj_indicatorOne_smul, Set.mem_preimage, mem_placesAboveConj_iff,
      under_conjPlace_eq_conjPlace_under, conjPlace_conjPlace]
    simp only [hu, or_true, ↓reduceIte, hY]
  rw [IsRootQuotient.map_eq_aeval_map (FiniteAdeleRing.algebraMap_comp_proj_eq u) ha hstar,
    FiniteAdeleRing.map_proj_indicatorOne_smul]
  simp only [mem_placesAboveConj_iff.2 (Or.inl hu), ↓reduceIte]

/-- **Norm roots on one side.** Let `E'/E` be a step for `μ` and `σ ∈ Gal(E'/E)`. Let
`T` be a set of places of `E` at which `μ` is trivial on the local units and which contains no
place together with its conjugate. Let `z` be a polynomial over the finite adeles of `E'` that is
`1` at every place not above `T`, and whose twisted norm along `σ`, with `p` factors, is `X`
modulo `P` at every place above `T`. Then `z` is a norm root for `P` (`Matrix.IsNormRoot`, for the
indicator of `placesAboveConj E E' T` and `kerCompNorm E E' μ`), and every root quotient `a` at
`γ` of `indicatorOne (placesAboveConj E E' T) • z` has component `z_u(γ_u)` at each place `u`
above `T`. -/
theorem IsStep.isNormRoot_of_one_side {μ : (𝔸ᶠ[E])ˣ →* M} [IsStep E E' μ] (σ : E' ≃ₐ[E] E')
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hμ : ∀ w ∈ T, ∀ x, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1)
    (hT : ∀ w ∈ T, w.conjPlace ∉ T) {p : ℕ} [NeZero p] {P z : (𝔸ᶠ[E'])[X]}
    (hz : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∉ T →
      z.map (FiniteAdeleRing.proj E' u).toRingHom = 1)
    (hP : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ T →
      P.map (FiniteAdeleRing.proj E' u).toRingHom ∣
        (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
          𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z).map
            (FiniteAdeleRing.proj E' u).toRingHom - X) :
    Matrix.IsNormRoot n (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) p
        (FiniteAdeleRing.indicatorOne (K := E') (placesAboveConj E E' T)) (kerCompNorm E E' μ)
        P z ∧
      ∀ γ a : Matrix n n 𝔸ᶠ[E'],
        IsRootQuotient (FiniteAdeleRing.indicatorOne (K := E') (placesAboveConj E E' T) • z) γ a →
        ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ T →
          (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix a =
            aeval ((FiniteAdeleRing.proj E' u).toRingHom.mapMatrix γ)
              (z.map (FiniteAdeleRing.proj E' u).toRingHom) := by
  -- `z` is coprime to `P`: `N(γ)` is invertible, and `z` is its first factor
  have h_coprime (γ : unitary (Matrix n n 𝔸ᶠ[E']))
      (hγ : (γ : Matrix n n 𝔸ᶠ[E']).charpoly = P) : IsCoprime P z := by
    have h_unit : (aeval (γ : Matrix n n 𝔸ᶠ[E']) (MonoidHom.twistedNorm
        (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) :
          (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) p z)) *
        (1 + FiniteAdeleRing.indicatorOne (K := E') (primesAbove (𝓞 E) (𝓞 E') T) •
          (star (γ : Matrix n n 𝔸ᶠ[E']) - 1)) = 1 := by
      rw [aeval_twistedNorm_eq_of_one_side σ hz hP hγ]
      refine FiniteAdeleRing.matrix_ext_mapMatrix fun u ↦ ?_
      rw [map_mul, FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul,
        FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul, map_one]
      split_ifs
      · rw [← map_mul, Unitary.mul_star_self_of_mem γ.prop, map_one]
      · rw [mul_one]
    have h := Matrix.isUnit_aeval_iff_isCoprime_charpoly.1
      ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h_unit))
    rw [hγ] at h
    exact MonoidHom.isCoprime_of_isCoprime_twistedNorm (Nat.pos_of_ne_zero (NeZero.ne p)) h
  refine ⟨Matrix.isNormRoot_iff.2 ⟨?_, fun γ hγ ↦ ⟨fun k B hB ↦ ?_, ?_⟩⟩,
    fun γ a ha u hu ↦ map_proj_eq_aeval_of_isRootQuotient_of_one_side hT hz ha hu⟩
  · -- off the places above `T` and their conjugates, `z` is `1`
    rw [FiniteAdeleRing.one_sub_indicatorOne, FiniteAdeleRing.polynomial_indicatorOne_smul_eq_iff]
    intro u hu
    rw [Set.mem_compl_iff, mem_placesAboveConj_iff, not_or] at hu
    rw [hz u hu.1, Polynomial.map_one]
  · exact IsStep.exists_mem_kerCompNorm_eq_det_aeval hμ hz (h_coprime γ hγ) hB
  · exact isRootQuotient_twistedNorm_of_one_side σ hT hz hP hγ

end NormRoot

end TauCeti.NumberField.IsCMField
