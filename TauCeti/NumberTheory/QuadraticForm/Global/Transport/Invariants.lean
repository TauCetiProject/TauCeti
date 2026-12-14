/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.FormInvariants
public import TauCeti.NumberTheory.QuadraticForm.Global.LocalRealization
public import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Predicates
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.LocalField.QuadraticForm.Hasse
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic

/-!
# Transporting systems of local invariants along field isomorphisms

A ring isomorphism `e : K ≃+* L` of number fields identifies the finite places of `K` with those
of `L`, `v ↦ σ v` with `σ = HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)`,
and the real places of `K` with those of `L`, `w ↦ ρ w` with
`ρ = NumberField.InfinitePlace.realEquivOfRingEquiv e`. A system of local invariants
`I : GlobalFormInvariants K` is carried to the system `GlobalFormInvariants.mapRingEquiv e I` over
`L`: it has the same rank, its global discriminant is the image of that of `I` under `e`, and its
Hasse sign at `σ v` and positive index at `ρ w` are those of `I` at `v` and `w`.

The reindexing must follow `e`: for complex conjugation on `ℚ(i)`, which exchanges the primes
`(2 + i)` and `(2 - i)`, a reindexing that kept each place fixed would read the Hasse sign of a
form at the wrong one of the two primes above `5`.

This file proves that the reindexed system is admissible exactly when `I` is, that the system of
the form `Q.transport f` transported along an `e`-semilinear equivalence `f` is the reindexed
system of `Q`, and that a family of local forms realizing `I` transports to a family realizing the
reindexed system: at a finite place `w` of `L` the transported form is the form at the
corresponding place of `K`, with coefficients moved by `adicCompletionCongr`, and at a real place
of `L` it is the real form at the corresponding real place of `K`.

## Main definitions

* `TauCeti.NumberField.QuadraticForm.GlobalFormInvariants.mapRingEquiv`: the bijection between
  the systems of local invariants over `K` and over `L` induced by `e : K ≃+* L`.

## Main results

* `GlobalFormInvariants.mapRingEquiv_symm`, `GlobalFormInvariants.mapRingEquiv_trans`: the
  reindexing is functorial in `e`.
* `GlobalFormInvariants.discrAtFinitePlace_mapRingEquiv`,
  `GlobalFormInvariants.discrAtRealPlace_mapRingEquiv`: the local discriminant of the reindexed
  system at a finite place of `L` is that of `I` at a finite place of `K` whose valuation `e`
  carries to it, moved by `adicCompletionCongr`, and at `ρ w` it is that of `I` at `w`;
  `GlobalFormInvariants.discrAtFinitePlace_eq_squareClassMap_symm` reads the finite-place
  statement backwards.
* `GlobalFormInvariants.hasseProduct_mapRingEquiv`: reindexing preserves the Hasse product.
* `GlobalFormInvariants.isAdmissible_mapRingEquiv_iff`: reindexing preserves admissibility.
* `QuadraticForm.equivalent_atRealPlace_transport`, `QuadraticForm.realSignature_transport`: at
  `ρ w` the localization of a transported form is isometric to the localization of the form at
  `w`, so the two have the same signature.
* `QuadraticForm.globalInvariants_transport`: the system of a transported form is the reindexed
  system of the form.
* `GlobalFormInvariants.IsLocalRealization.mapRingEquiv`: a family of local forms realizing `I`
  transports to a family realizing the reindexed system.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), §63 and §66 for the local
  invariants of a global form.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.NumberField.QuadraticForm.GlobalFormInvariants

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M]

/-- **Reindexing a system of local invariants along a field isomorphism.** A ring isomorphism
`e : K ≃+* L` of number fields carries a system `I` over `K` to the system over `L` with the same
rank, the image under `e` of the global discriminant, the Hasse sign of `I` at the corresponding
finite place of `K` and the positive index of `I` at the corresponding real place of `K`.

The definition is exposed so that the reindexed system has rank `I.rank` definitionally: a family
of local forms realizing it lives on the coordinate space of the rank of `I`. -/
@[expose]
def mapRingEquiv (e : K ≃+* L) : GlobalFormInvariants K ≃ GlobalFormInvariants L where
  toFun I :=
    { rank := I.rank
      discr := (e : K →+* L).squareClassMap I.discr
      finiteHasse := fun w ↦
        I.finiteHasse ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w)
      realPositiveIndex := fun w ↦ I.realPositiveIndex ((realEquivOfRingEquiv e).symm w) }
  invFun J :=
    { rank := J.rank
      discr := (e.symm : L →+* K).squareClassMap J.discr
      finiteHasse := fun v ↦
        J.finiteHasse (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v)
      realPositiveIndex := fun w ↦ J.realPositiveIndex (realEquivOfRingEquiv e w) }
  left_inv I := by
    ext : 1
    · rfl
    · exact RingEquiv.squareClassMap_symm_squareClassMap e I.discr
    · exact funext fun v ↦ congrArg I.finiteHasse (Equiv.symm_apply_apply _ v)
    · exact funext fun w ↦ congrArg I.realPositiveIndex (Equiv.symm_apply_apply _ w)
  right_inv J := by
    ext : 1
    · rfl
    · exact RingEquiv.squareClassMap_squareClassMap_symm e J.discr
    · exact funext fun w ↦ congrArg J.finiteHasse (Equiv.apply_symm_apply _ w)
    · exact funext fun w ↦ congrArg J.realPositiveIndex (Equiv.apply_symm_apply _ w)

variable (e : K ≃+* L) (I : GlobalFormInvariants K)

/-- Reindexing keeps the rank. -/
@[simp]
theorem rank_mapRingEquiv : (mapRingEquiv e I).rank = I.rank :=
  (rfl)

/-- The discriminant of the reindexed system is the image of the discriminant under `e`. -/
@[simp]
theorem discr_mapRingEquiv : (mapRingEquiv e I).discr = (e : K →+* L).squareClassMap I.discr :=
  (rfl)

/-- The Hasse sign of the reindexed system at a finite place `w` of `L` is the Hasse sign of the
system at the corresponding finite place of `K`. -/
theorem finiteHasse_mapRingEquiv_def (w : HeightOneSpectrum (𝓞 L)) :
    (mapRingEquiv e I).finiteHasse w =
      I.finiteHasse ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w) :=
  (rfl)

/-- The positive index of the reindexed system at a real place `w` of `L` is the positive index of
the system at the corresponding real place of `K`. -/
theorem realPositiveIndex_mapRingEquiv_def (w : {w : InfinitePlace L // w.IsReal}) :
    (mapRingEquiv e I).realPositiveIndex w =
      I.realPositiveIndex ((realEquivOfRingEquiv e).symm w) :=
  (rfl)

-- `@[simp↓]`, not `@[simp]`: the simp lemma `HeightOneSpectrum.equivOfRingEquiv_apply` rewrites
-- the place on the left-hand side before a post-order lemma could match it.
/-- The Hasse sign of the reindexed system at the finite place corresponding to `v` is the Hasse
sign of the system at `v`. -/
@[simp↓]
theorem finiteHasse_mapRingEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (mapRingEquiv e I).finiteHasse
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) =
      I.finiteHasse v := by
  rw [finiteHasse_mapRingEquiv_def, Equiv.symm_apply_apply]

/-- The positive index of the reindexed system at the real place corresponding to `w` is the
positive index of the system at `w`. -/
@[simp]
theorem realPositiveIndex_mapRingEquiv (w : {w : InfinitePlace K // w.IsReal}) :
    (mapRingEquiv e I).realPositiveIndex (realEquivOfRingEquiv e w) = I.realPositiveIndex w := by
  rw [realPositiveIndex_mapRingEquiv_def, Equiv.symm_apply_apply]

-- Not `@[simp]`: simp proves it from `realNegativeIndex_def` and `realPositiveIndex_mapRingEquiv`.
/-- The negative index of the reindexed system at the real place corresponding to `w` is the
negative index of the system at `w`. -/
theorem realNegativeIndex_mapRingEquiv (w : {w : InfinitePlace K // w.IsReal}) :
    (mapRingEquiv e I).realNegativeIndex (realEquivOfRingEquiv e w) = I.realNegativeIndex w := by
  rw [realNegativeIndex_def, realNegativeIndex_def, rank_mapRingEquiv,
    realPositiveIndex_mapRingEquiv]

-- Not `@[simp]`: simp proves it from `realHasse_def` and `realPositiveIndex_mapRingEquiv`.
/-- The real Hasse sign of the reindexed system at the real place corresponding to `w` is the real
Hasse sign of the system at `w`. -/
theorem realHasse_mapRingEquiv (w : {w : InfinitePlace K // w.IsReal}) :
    (mapRingEquiv e I).realHasse (realEquivOfRingEquiv e w) = I.realHasse w := by
  simp only [realHasse_def, realNegativeIndex_mapRingEquiv]

/-- The identity reindexes every system to itself. -/
@[simp]
theorem mapRingEquiv_refl : mapRingEquiv (RingEquiv.refl K) = Equiv.refl _ := by
  ext I : 2
  · rfl
  · simp
  · funext v
    simp only [finiteHasse_mapRingEquiv_def, RingOfIntegers.mapRingEquiv_refl,
      HeightOneSpectrum.equivOfRingEquiv_refl, Equiv.refl_symm, Equiv.refl_apply]
  · funext w
    simp [realPositiveIndex_mapRingEquiv_def]

/-- Reindexing along a composite of field isomorphisms is the composite of the reindexings. -/
theorem mapRingEquiv_trans (e' : L ≃+* M) :
    mapRingEquiv (e.trans e') = (mapRingEquiv e).trans (mapRingEquiv e') := by
  ext I : 2
  · rfl
  · simp [RingEquiv.toRingHom_trans, RingHom.squareClassMap_comp]
  · funext w
    simp only [Equiv.trans_apply, finiteHasse_mapRingEquiv_def, RingOfIntegers.mapRingEquiv_trans,
      HeightOneSpectrum.equivOfRingEquiv_trans, Equiv.symm_trans_apply]
  · funext w
    simp only [Equiv.trans_apply, realPositiveIndex_mapRingEquiv_def, realEquivOfRingEquiv_trans,
      Equiv.symm_trans_apply]

/-- Reindexing along `e.symm` inverts reindexing along `e`. -/
@[simp]
theorem mapRingEquiv_symm : (mapRingEquiv e).symm = mapRingEquiv e.symm :=
  Equiv.ext fun J ↦ by
    rw [Equiv.symm_apply_eq, ← Equiv.trans_apply, ← mapRingEquiv_trans, RingEquiv.symm_trans_self,
      mapRingEquiv_refl, Equiv.refl_apply]

/-- The discriminant of the reindexed system at a finite place `w` of `L` is the discriminant of
the system at a finite place `v` of `K` whose valuation `e` carries to that of `w`, moved to `L_w`
by the isomorphism of completions extending `e`. -/
theorem discrAtFinitePlace_mapRingEquiv {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} (he : ∀ x, w.valuation L (e x) = v.valuation K x) :
    (mapRingEquiv e I).discrAtFinitePlace w =
      (adicCompletionCongr v w e he : v.adicCompletion K →+* w.adicCompletion L).squareClassMap
        (I.discrAtFinitePlace v) := by
  rw [discrAtFinitePlace_def, discrAtFinitePlace_def, discr_mapRingEquiv, ← LinearMap.comp_apply,
    ← RingHom.squareClassMap_comp, ← LinearMap.comp_apply, ← RingHom.squareClassMap_comp]
  congr 2
  exact RingHom.ext fun x ↦ (adicCompletionCongr_algebraMap he x).symm

/-- The discriminant of the system at a finite place `v` of `K` is the discriminant of the
reindexed system at a finite place `w` of `L` whose valuation `e` carries to that of `v`, moved back
to `K_v` by the inverse of the isomorphism of completions extending `e`. -/
theorem discrAtFinitePlace_eq_squareClassMap_symm {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} (he : ∀ x, w.valuation L (e x) = v.valuation K x) :
    I.discrAtFinitePlace v =
      ((adicCompletionCongr v w e he).symm :
          w.adicCompletion L →+* v.adicCompletion K).squareClassMap
        ((mapRingEquiv e I).discrAtFinitePlace w) := by
  rw [discrAtFinitePlace_mapRingEquiv e I he, RingEquiv.squareClassMap_symm_squareClassMap]

-- Not `@[simp]`: simp proves it by unfolding `discrAtRealPlace_def` and composing the square-class
-- maps.
/-- The discriminant of the reindexed system at the real place corresponding to `w` is the
discriminant of the system at `w`. -/
theorem discrAtRealPlace_mapRingEquiv (w : {w : InfinitePlace K // w.IsReal}) :
    (mapRingEquiv e I).discrAtRealPlace (realEquivOfRingEquiv e w) = I.discrAtRealPlace w := by
  rw [discrAtRealPlace_def, discrAtRealPlace_def, discr_mapRingEquiv, ← LinearMap.comp_apply,
    ← RingHom.squareClassMap_comp]
  congr 2
  ext x
  simp [coe_realEquivOfRingEquiv]

open scoped Classical in
/-- Reindexing preserves the Hasse product. -/
@[simp]
theorem hasseProduct_mapRingEquiv : (mapRingEquiv e I).hasseProduct = I.hasseProduct := by
  rw [hasseProduct_def, hasseProduct_def,
    ← finprod_comp_equiv (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)),
    ← (realEquivOfRingEquiv e).prod_comp]
  simp only [finiteHasse_mapRingEquiv, realHasse_mapRingEquiv]

/-- Reindexing along a field isomorphism carries admissible systems to admissible systems. -/
theorem IsAdmissible.mapRingEquiv {I : GlobalFormInvariants K} (hI : I.IsAdmissible) :
    (mapRingEquiv e I).IsAdmissible := by
  set σ := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  refine ⟨hI.one_le_rank, fun w ↦ ?_, fun w ↦ ?_, ?_, fun hn w ↦ ?_, fun hn w hd ↦ ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (realEquivOfRingEquiv e).surjective w
    simpa using hI.realPositiveIndex_le_rank w
  · obtain ⟨w, rfl⟩ := (realEquivOfRingEquiv e).surjective w
    rw [discrAtRealPlace_mapRingEquiv, realNegativeIndex_mapRingEquiv]
    exact hI.discrAtRealPlace_eq w
  · exact (hI.hasFiniteMulSupport_finiteHasse.preimage σ.symm.injective.injOn).subset
      fun _ hw ↦ hw
  · obtain ⟨v, rfl⟩ := σ.surjective w
    exact (finiteHasse_mapRingEquiv e I v).trans (hI.finiteHasse_eq_one_of_rank_eq_one hn v)
  · obtain ⟨v, rfl⟩ := σ.surjective w
    rw [finiteHasse_mapRingEquiv]
    refine hI.finiteHasse_eq_one_of_rank_eq_two hn v ?_
    rw [discrAtFinitePlace_eq_squareClassMap_symm e I (e.valuation_equivOfRingEquiv v), hd,
      RingHom.squareClassMap_apply]
    exact congrArg squareClass (Units.ext (by simp))
  · rw [hasseProduct_mapRingEquiv]
    exact hI.hasseProduct_eq_one

/-- **Reindexing preserves admissibility.** The reindexed system is admissible exactly when the
system is. -/
@[simp]
theorem isAdmissible_mapRingEquiv_iff : (mapRingEquiv e I).IsAdmissible ↔ I.IsAdmissible := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapRingEquiv e⟩
  simpa [← mapRingEquiv_symm] using h.mapRingEquiv e.symm

end TauCeti.NumberField.QuadraticForm.GlobalFormInvariants

namespace QuadraticForm

open TauCeti TauCeti.NumberField.QuadraticForm

variable {K L : Type*} [Field K] [Field L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module L V']

/-- At corresponding real places, the localization of a transported form is isometric to the
localization of the form: both are scalar extensions along the same real embedding. -/
theorem equivalent_atRealPlace_transport (Q : _root_.QuadraticForm K V) {e : K ≃+* L}
    (f : V ≃ₛₗ[(e : K →+* L)] V') (w : {w : InfinitePlace K // w.IsReal}) :
    ((Q.transport f).atRealPlace (realEquivOfRingEquiv e w)).Equivalent (Q.atRealPlace w) := by
  rw [atRealPlace_transport]
  exact ⟨(QuadraticMap.IsometryEquiv.mk _ (QuadraticMap.transport_apply_apply _ _)).symm⟩

/-- The positive index of a transported form at the real place corresponding to `w` is the
positive index of the form at `w`. -/
@[simp]
theorem realPositiveIndex_transport (Q : _root_.QuadraticForm K V) {e : K ≃+* L}
    (f : V ≃ₛₗ[(e : K →+* L)] V') (w : {w : InfinitePlace K // w.IsReal}) :
    (Q.transport f).realPositiveIndex (realEquivOfRingEquiv e w) = Q.realPositiveIndex w := by
  rw [realPositiveIndex_eq_sigPos, realPositiveIndex_eq_sigPos,
    (equivalent_atRealPlace_transport Q f w).sigPos_eq]

/-- The negative index of a transported form at the real place corresponding to `w` is the
negative index of the form at `w`. -/
@[simp]
theorem realNegativeIndex_transport (Q : _root_.QuadraticForm K V) {e : K ≃+* L}
    (f : V ≃ₛₗ[(e : K →+* L)] V') (w : {w : InfinitePlace K // w.IsReal}) :
    (Q.transport f).realNegativeIndex (realEquivOfRingEquiv e w) = Q.realNegativeIndex w := by
  rw [realNegativeIndex_eq_sigNeg, realNegativeIndex_eq_sigNeg,
    (equivalent_atRealPlace_transport Q f w).sigNeg_eq]

/-- The real signature of a transported form at the real place corresponding to `w` is the real
signature of the form at `w`. -/
@[simp]
theorem realSignature_transport (Q : _root_.QuadraticForm K V) {e : K ≃+* L}
    (f : V ≃ₛₗ[(e : K →+* L)] V') (w : {w : InfinitePlace K // w.IsReal}) :
    (Q.transport f).realSignature (realEquivOfRingEquiv e w) = Q.realSignature w := by
  rw [realSignature_eq_iff, realPositiveIndex_transport, realNegativeIndex_transport,
    realSignature_fst, realSignature_snd]
  exact ⟨rfl, rfl⟩

variable [NumberField K] [NumberField L] [FiniteDimensional K V] [FiniteDimensional L V']

/-- **The system of a transported form.** The system of local invariants of the form
`Q.transport f`, transported along an `e`-semilinear equivalence `f`, is the system of `Q`
reindexed along `e`. -/
theorem globalInvariants_transport (Q : _root_.QuadraticForm K V) {e : K ≃+* L}
    (f : V ≃ₛₗ[(e : K →+* L)] V') (h : (Q.transport f).Nondegenerate) :
    (Q.transport f).globalInvariants h =
      GlobalFormInvariants.mapRingEquiv e
        (Q.globalInvariants ((QuadraticMap.nondegenerate_transport_iff f Q).mp h)) := by
  have hQ := (QuadraticMap.nondegenerate_transport_iff f Q).mp h
  ext : 1
  · rw [globalInvariants_rank, GlobalFormInvariants.rank_mapRingEquiv, globalInvariants_rank]
    exact f.finrank_eqₛₗ.symm
  · rw [globalInvariants_discr, GlobalFormInvariants.discr_mapRingEquiv, globalInvariants_discr]
    exact discr_formClass_eq_squareClassMap_of_semilinearEquiv hQ h f
      (QuadraticMap.transport_apply_apply f Q)
  · funext w
    obtain ⟨v, rfl⟩ :=
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).surjective w
    rw [GlobalFormInvariants.finiteHasse_mapRingEquiv, globalInvariants_finiteHasse,
      globalInvariants_finiteHasse]
    exact finiteHasse_eq_of_semilinearEquiv_of_valuation_eq hQ h f
      (QuadraticMap.transport_apply_apply f Q) (e.valuation_equivOfRingEquiv v)
  · funext w
    obtain ⟨w, rfl⟩ := (realEquivOfRingEquiv e).surjective w
    rw [GlobalFormInvariants.realPositiveIndex_mapRingEquiv, globalInvariants_realPositiveIndex,
      globalInvariants_realPositiveIndex]
    exact realPositiveIndex_transport Q f w

end QuadraticForm

namespace TauCeti.NumberField.QuadraticForm.GlobalFormInvariants.IsLocalRealization

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- **Transport of a local realization.** A family `(U, R)` of local forms realizing `I`
transports along `e : K ≃+* L` to a family realizing the reindexed system: at a finite place `w`
of `L` the form `U v` at the corresponding place `v` of `K`, with coefficients moved by the
isomorphism `adicCompletionCongr : K_v ≃+* L_w` extending `e`, and at a real place of `L` the real
form at the corresponding real place of `K`. -/
theorem mapRingEquiv {I : GlobalFormInvariants K}
    {U : ∀ v : HeightOneSpectrum (𝓞 K),
      _root_.QuadraticForm (v.adicCompletion K) (Fin I.rank → v.adicCompletion K)}
    {R : {w : InfinitePlace K // w.IsReal} → _root_.QuadraticForm ℝ (Fin I.rank → ℝ)}
    (hL : I.IsLocalRealization U R) (e : K ≃+* L) :
    (GlobalFormInvariants.mapRingEquiv e I).IsLocalRealization
      (fun w ↦
        (U ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w)).transport
          (LinearEquiv.piCongrRightₛₗ fun _ ↦
            (adicCompletionCongr _ w e (e.valuation_equivOfRingEquiv_symm w)).toSemilinearEquiv))
      (fun w ↦ R ((realEquivOfRingEquiv e).symm w)) where
  nondegenerate_finite w :=
    (QuadraticMap.nondegenerate_transport_iff _ _).mpr (hL.nondegenerate_finite _)
  discr_finite w :=
    (discr_formClass_eq_squareClassMap_of_semilinearEquiv (hL.nondegenerate_finite _) _ _
      (QuadraticMap.transport_apply_apply _ _)).trans <| by
        rw [hL.discr_finite,
          discrAtFinitePlace_mapRingEquiv e I (e.valuation_equivOfRingEquiv_symm w)]
  localHasse_finite w := by
    let _ : Finite (𝓞 K ⧸ ((HeightOneSpectrum.equivOfRingEquiv
        (RingOfIntegers.mapRingEquiv e)).symm w).asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient (HeightOneSpectrum.ne_bot _)
    exact (congrArg RegularFormClass.localHasse (formClass_transport _)).trans
      ((RegularFormClass.localHasse_mapRingEquiv _ _).trans (hL.localHasse_finite _))
  nondegenerate_real w := hL.nondegenerate_real _
  sigPos_real w := hL.sigPos_real _

end TauCeti.NumberField.QuadraticForm.GlobalFormInvariants.IsLocalRealization
