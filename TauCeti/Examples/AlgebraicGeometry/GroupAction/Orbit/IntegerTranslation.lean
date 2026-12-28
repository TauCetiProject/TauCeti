/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Discrete
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The integers translating the affine line over `ℚ`

The constant group scheme `ℤ_ℚ` is locally of finite type over `ℚ` but not quasi-compact. It acts on
the affine line `Spec ℚ[X]` by translation, and the orbit of `0` consists of the closed points
`X = n` for `n ∈ ℤ`. This orbit is dense, since a nonzero polynomial has finitely many roots, but
not open, since every nonempty open subset of the line contains the generic point. So it is not
locally closed. For a group scheme and a scheme which are locally of finite type and quasi-compact
over a field, the orbits of rational points are locally closed
(`TauCeti.SchemeAction.isLocallyClosed_orbit`); quasi-compactness of the group cannot be dropped.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Polynomial

namespace TauCeti.Examples.IntegerTranslation

open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

noncomputable section

/-- The affine line over `ℚ`. -/
local notation "𝔸¹" => Over.mk (Spec.algebraMap ℚ ℚ[X])

/-- The constant group scheme `ℤ_ℚ`. The group law of `ℤ` is written multiplicatively. -/
local notation "ℤ_ℚ" => sigmaConstOver (S := Spec (CommRingCat.of ℚ)) (Multiplicative ℤ)

/-- Translation of the affine line by `a`, given on coordinates by `X ↦ X + a`. -/
private def shift (a : ℚ) : 𝔸¹ ⟶ 𝔸¹ := specOverMap (taylorAlgHom a)

private theorem shift_comp (a b : ℚ) : shift a ≫ shift b = shift (a + b) :=
  (specOverMap_comp _ _).symm.trans
    (congrArg specOverMap (AlgHom.ext fun f ↦ taylor_taylor f a b))

private theorem shift_zero : shift 0 = 𝟙 _ :=
  (congrArg specOverMap (AlgHom.ext taylor_zero)).trans specOverMap_id

/-- The rational point `X = a` of the affine line. -/
def point (a : ℚ) : 𝟙_ (Over (Spec (.of ℚ))) ⟶ 𝔸¹ :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom a))) <| by
    have h : (evalRingHom a).comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ := RingHom.ext fun r ↦ by simp
    exact (Spec.map_comp _ _).symm.trans (by
      rw [← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id, Over.tensorUnit_hom])

/-- The scheme morphism underlying the point `X = a` is the spectrum of evaluation at `a`. -/
@[simp]
theorem point_left (a : ℚ) : (point a).left = Spec.map (CommRingCat.ofHom (evalRingHom a)) :=
  (rfl)

/-- The integers acting on the affine line by translations: `n` acts by `X ↦ X + n` on
coordinates. -/
def translation : Multiplicative ℤ →* Aut 𝔸¹ :=
  .mk' (fun n ↦ ⟨⟨shift n.toAdd, shift (-n.toAdd), by rw [shift_comp, add_neg_cancel, shift_zero],
    by rw [shift_comp, neg_add_cancel, shift_zero]⟩⟩) fun m n ↦ by
      rw [Aut.ext_iff, Aut.mul_asIso]
      refine Iso.ext ((congrArg shift ?_).trans (shift_comp _ _).symm)
      rw [toAdd_mul, Int.cast_add, add_comm]

/-- The scheme morphism underlying translation by `n` is the spectrum of `X ↦ X + n`. -/
@[simp]
theorem translation_hom_left (n : ℤ) :
    (translation (Multiplicative.ofAdd n)).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (taylorAlgHom (n : ℚ)).toRingHom) := by
  -- By definition `translation (ofAdd n)` is the automorphism with underlying morphism `shift n`.
  have hn : (translation (Multiplicative.ofAdd n)).asIso.hom = shift n := rfl
  rw [hn, shift, specOverMap_left]

/-- Translation by `n` moves the point `X = a` to the point `X = a + n`. -/
theorem point_translation (a : ℚ) (n : ℤ) :
    point a ≫ (translation (Multiplicative.ofAdd n)).asIso.hom = point (a + n) := by
  have h : (evalRingHom a).comp (taylorAlgHom (n : ℚ)).toRingHom = evalRingHom (a + n) :=
    RingHom.ext fun f ↦ taylor_eval _ f a
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, translation_hom_left, point_left, point_left]
  exact (Spec.map_comp _ _).symm.trans (congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) h)

/-- The action of `ℤ_ℚ` on the affine line by translation. -/
@[instance_reducible]
def translationAction : ModObj ℤ_ℚ 𝔸¹ :=
  ModObj.ofMonoidHomAut ((isSplitBy_sigmaConstOverSection _ _).sectionsCover 𝔸¹) translation

attribute [local instance] translationAction

/-- The section of `ℤ_ℚ` at `n` acts on the points of the affine line as translation by `n`. -/
theorem sigmaConstOverSection_smul (n : ℤ) {T : Over (Spec (.of ℚ))} (x : T ⟶ 𝔸¹) :
    (toUnit T ≫ sigmaConstOverSection (Spec (.of ℚ)) (Multiplicative ℤ) (Multiplicative.ofAdd n)) •
      x = x ≫ (translation (Multiplicative.ofAdd n)).asIso.hom := by
  rw [← ModObj.comp_monoidHomAut_apply_hom, translationAction, ModObj.monoidHomAut_ofMonoidHomAut]

/-- The section of `ℤ_ℚ` at `n` sends the point `X = 0` to the point `X = n`. -/
theorem sigmaConstOverSection_smul_point_zero (n : ℤ) :
    sigmaConstOverSection (Spec (.of ℚ)) (Multiplicative ℤ) (Multiplicative.ofAdd n) • point 0 =
      point n := by
  have h := sigmaConstOverSection_smul n (point 0)
  rwa [toUnit_unit, Category.id_comp, point_translation, zero_add] at h

/-- **The orbit of `0` under the integers translating the line** consists of the closed points
`X = n`, for `n ∈ ℤ`. -/
theorem mem_orbit_zero_iff (p : PrimeSpectrum ℚ[X]) :
    p ∈ SchemeAction.orbit ℤ_ℚ (point 0) ↔ ∃ n : ℤ, p.asIdeal = Ideal.span {X - C (n : ℚ)} := by
  rw [SchemeAction.orbit_eq_iUnion _ _ (isSplitBy_sigmaConstOverSection _ _).exists_left_apply_eq]
  refine Set.mem_iUnion.trans (Multiplicative.toAdd.exists_congr fun n ↦ ?_)
  rw [← ofAdd_toAdd n, sigmaConstOverSection_smul_point_zero, toAdd_ofAdd, ← ker_evalRingHom,
    point_left]
  -- The map of spaces underlying `Spec.map φ` is `PrimeSpectrum.comap φ`.
  change p ∈ Set.range (PrimeSpectrum.comap (evalRingHom (n.toAdd : ℚ))) ↔ _
  refine ⟨?_, fun h ↦ ⟨⊥, PrimeSpectrum.ext h.symm⟩⟩
  rintro ⟨q, rfl⟩
  rw [PrimeSpectrum.comap_asIdeal, (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top]
  exact (RingHom.ker_eq_comap_bot _).symm

/-- The closed point `X = n` of the affine line. -/
private def closedPoint (n : ℤ) : PrimeSpectrum ℚ[X] :=
  ⟨Ideal.span {X - C (n : ℚ)},
    (Ideal.span_singleton_prime (X_sub_C_ne_zero _)).mpr (prime_X_sub_C _)⟩

/-- The orbit of `0` under the integers is dense in the affine line. -/
theorem dense_orbit_zero : Dense (SchemeAction.orbit ℤ_ℚ (point 0)) := by
  refine dense_iff_closure_eq.mpr
    ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (R := ℚ[X]) _).symm.trans ?_)
  refine (PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr fun f hf ↦ ?_
  have hroot (n : ℤ) : IsRoot f (n : ℚ) := dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp
    ((PrimeSpectrum.mem_vanishingIdeal _ f).mp hf (closedPoint n)
      ((mem_orbit_zero_iff _).mpr ⟨n, rfl⟩)))
  have hf0 : f = 0 := eq_zero_of_infinite_isRoot f
    ((Set.infinite_range_of_injective Int.cast_injective).mono (Set.range_subset_iff.mpr hroot))
  simp [hf0]

/-- The orbit of `0` under the integers is not open in the affine line. -/
theorem not_isOpen_orbit_zero : ¬ IsOpen (SchemeAction.orbit ℤ_ℚ (point 0)) := fun h ↦ by
  -- An open set containing the point `X = 0` contains the generic point.
  obtain ⟨n, hn⟩ := (mem_orbit_zero_iff ⊥).mp
    (((PrimeSpectrum.le_iff_specializes ⊥ (closedPoint 0)).mp bot_le).mem_open h
      ((mem_orbit_zero_iff _).mpr ⟨0, rfl⟩))
  exact X_sub_C_ne_zero _ (Ideal.span_singleton_eq_bot.mp hn.symm)

/-- **The orbit of `0` under the integers is not locally closed.** -/
theorem not_isLocallyClosed_orbit_zero :
    ¬ IsLocallyClosed (SchemeAction.orbit ℤ_ℚ (point 0)) := fun h ↦ by
  have h' := h.isOpen_coborder
  rw [coborder_eq_union_closure_compl, dense_orbit_zero.closure_eq, Set.compl_univ,
    Set.union_empty] at h'
  exact not_isOpen_orbit_zero h'

-- The group scheme `ℤ_ℚ` is locally of finite type over `ℚ`, but not quasi-compact.
example : LocallyOfFiniteType (sigmaConstOver (S := Spec (.of ℚ)) (Multiplicative ℤ)).hom :=
  inferInstance

example : ¬ CompactSpace (sigmaConstOver (S := Spec (.of ℚ)) (Multiplicative ℤ)).left :=
  not_compactSpace_sigmaConstOver

end

end TauCeti.Examples.IntegerTranslation
