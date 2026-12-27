/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Basic
public import TauCeti.AlgebraicGeometry.GroupAction.GaloisCovering
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.NumberTheory.Zsqrtd.Basic

/-!
# `Spec ℤ√d → Spec ℤ` is a Galois covering that is not étale

Conjugation `a + b√d ↦ a - b√d` makes the group `ℤˣ = {±1}` of order two act on `Spec ℤ√d` over
`Spec ℤ`. For `d ≠ 0` the projection `Spec ℤ√d → Spec ℤ` is a Galois covering with this group in
the pointwise sense of `TauCeti.SchemeAction.IsGaloisCovering`: a point of `Spec ℤ√d` with values
in a field `k` of characteristic zero is a square root of `d` in `k`, two square roots of `d`
agree up to sign, and the two signs give different points as `d ≠ 0`. The projection is finite,
hence proper, and surjective, since `ℤ√d` is free of rank two over `ℤ`.

Its ramification locus is the zero locus of `2√d`, for every `d`. Every `ℤ`-derivation `D` out of
`ℤ√d` is determined by `D √d`, which `2√d` kills since `2√d D √d = D d = 0`. Conversely
`x ↦ x.im` modulo `2√d` is a derivation `ℤ√d → ℤ√d ⧸ (2√d)` over `ℤ` sending `√d` to `1`. So
every prime above `2` is ramified (for `ℤ[i] = ℤ√(-1)`, `2 = -i (1 + i)²`), and so is every prime
containing `√d`. In particular the Kähler differentials are nonzero, `ℤ√d` is not formally
unramified over `ℤ`, and the projection is not étale. So being a Galois covering in this sense is
strictly weaker than being a finite étale Galois covering.

## Main definitions

* `Zsqrtd.conjAction d`: the action of `ℤˣ` on `Spec ℤ√d` in which `-1` acts by conjugation.
* `Zsqrtd.imDerivation d`: the derivation `x ↦ x.im` modulo `2√d`.

## Main results

* `Zsqrtd.ramificationLocus_specAlgebraMap`: the ramification locus of `Spec ℤ√d → Spec ℤ` is the
  zero locus of `2√d`.
* `Zsqrtd.zeroLocus_two_subset_ramificationLocus`: `Spec ℤ√d → Spec ℤ` is ramified at every
  point above `2`.
* `Zsqrtd.nontrivial_kaehlerDifferential`, `Zsqrtd.not_formallyUnramified`: `ℤ√d` is not formally
  unramified over `ℤ`.
* `Zsqrtd.isFinite_specAlgebraMap`: `Spec ℤ√d → Spec ℤ` is finite, so proper.
* `Zsqrtd.isGaloisCovering_conjAction`: for `d ≠ 0`, `Spec ℤ√d → Spec ℤ` is a Galois covering
  with the group `ℤˣ` acting through `Zsqrtd.conjAction`.
* `Zsqrtd.not_etale_specAlgebraMap`: `Spec ℤ√d → Spec ℤ` is not étale.

## References

* [ShortProof]: the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, as cited by the References of
  `TauCeti.AlgebraicGeometry.GroupAction.GaloisCovering`, the module of
  `TauCeti.SchemeAction.IsGaloisCovering`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace Zsqrtd

variable {d : ℤ}

/-- The derivation `x ↦ x.im` modulo `2√d`, from `ℤ√d` to `ℤ√d ⧸ (2√d)` over `ℤ`. It is a
derivation because `x * y.im + y * x.im - (x * y).im = 2 x.im y.im √d`. -/
noncomputable def imDerivation (d : ℤ) :
    Derivation ℤ (ℤ√d) (ℤ√d ⧸ Ideal.span {(2 * sqrtd : ℤ√d)}) :=
  Derivation.mk'
    { toFun x := Ideal.Quotient.mk _ x.im
      map_add' := by simp
      map_smul' := by simp } fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        ← map_mul, ← map_add, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.mem_span_singleton'.2 ⟨-((x.im * y.im : ℤ) : ℤ√d), by ext <;> simp <;> ring⟩

@[simp]
theorem imDerivation_apply (x : ℤ√d) : imDerivation d x = Ideal.Quotient.mk _ (x.im : ℤ√d) := by
  simp [imDerivation]

/-- A `ℤ`-derivation out of `ℤ√d` is determined by its value at `√d`: `D x = x.im • D √d`. -/
theorem derivation_apply_eq_im_smul {M : Type*} [AddCommMonoid M] [Module (ℤ√d) M]
    [Module ℤ M] (D : Derivation ℤ (ℤ√d) M) (x : ℤ√d) : D x = (x.im : ℤ√d) • D sqrtd := by
  have hint (n : ℤ) : D n = 0 := by simpa using D.map_algebraMap n
  obtain ⟨a, b⟩ := x
  rw [decompose]
  simp [D.leibniz, hint]

/-- `2√d` kills the value at `√d` of a `ℤ`-derivation out of `ℤ√d`, as `√d * √d = d`. -/
theorem two_mul_sqrtd_smul_derivation_sqrtd {M : Type*} [AddCommMonoid M] [Module (ℤ√d) M]
    [Module ℤ M] (D : Derivation ℤ (ℤ√d) M) : (2 * sqrtd : ℤ√d) • D sqrtd = 0 := by
  have h := D.leibniz sqrtd sqrtd
  rw [dmuld, ← eq_intCast (algebraMap ℤ (ℤ√d)), D.map_algebraMap] at h
  rw [two_mul, add_smul, ← h]

/-- **The ramification locus of `Spec ℤ√d → Spec ℤ` is the zero locus of `2√d`**: the primes above
`2` together with the primes containing `√d`. -/
theorem ramificationLocus_specAlgebraMap :
    (Spec.algebraMap ℤ (ℤ√d)).ramificationLocus = PrimeSpectrum.zeroLocus {2 * sqrtd} := by
  refine subset_antisymm (AlgHom.ramificationLocus_specMap_subset_zeroLocus
    (Algebra.ofId ℤ (ℤ√d)) _ fun M _ _ _ _ D _ t ↦ ?_) ?_
  · rw [derivation_apply_eq_im_smul, smul_comm, two_mul_sqrtd_smul_derivation_sqrtd, smul_zero]
  have hsupp : Module.support (ℤ√d) (ℤ√d ⧸ Ideal.span {(2 * sqrtd : ℤ√d)}) =
      PrimeSpectrum.zeroLocus {2 * sqrtd} := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, PrimeSpectrum.zeroLocus_span]
  rw [← hsupp]
  refine RingHom.support_subset_ramificationLocus_specMap _ (imDerivation d) (fun n ↦ by simp) ?_
  -- the derivation sends `√d` to `1`, and the class of `x` is `x • 1`
  refine Submodule.eq_top_iff'.2 fun m ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
  have h1 : imDerivation d sqrtd = 1 := by simp
  simpa [Algebra.smul_def] using
    Submodule.smul_mem _ x (Submodule.subset_span ⟨sqrtd, h1⟩ :
      (1 : ℤ√d ⧸ Ideal.span {(2 * sqrtd : ℤ√d)}) ∈
        Submodule.span (ℤ√d) (Set.range (imDerivation d)))

/-- **`Spec ℤ√d → Spec ℤ` is ramified at every point above `2`**: the zero locus of `2` lies in the
ramification locus. -/
theorem zeroLocus_two_subset_ramificationLocus :
    PrimeSpectrum.zeroLocus {2} ⊆ (Spec.algebraMap ℤ (ℤ√d)).ramificationLocus := by
  rw [ramificationLocus_specAlgebraMap, PrimeSpectrum.zeroLocus_singleton_mul]
  exact Set.subset_union_left

/-- The Kähler differentials of `ℤ√d` over `ℤ` are nonzero: `Zsqrtd.imDerivation` is a nonzero
derivation. -/
instance nontrivial_kaehlerDifferential : Nontrivial Ω[ℤ√d⁄ℤ] := by
  rw [← not_subsingleton_iff_nontrivial]
  intro h
  -- `imDerivation` factors through `Ω = 0`, but sends `√d` to `1 ≠ 0`
  have hD : imDerivation d sqrtd = 0 := by
    rw [← (imDerivation d).liftKaehlerDifferential_comp_D,
      Subsingleton.elim (KaehlerDifferential.D ℤ _ _) 0, map_zero]
  -- `2√d` is not a unit, since `2` is not
  have : Nontrivial (ℤ√d ⧸ Ideal.span {(2 * sqrtd : ℤ√d)}) :=
    Ideal.Quotient.nontrivial_iff.2 <| ne_top_of_le_ne_top span_two_ne_top
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _))
  simp at hD

/-- `ℤ√d` is not formally unramified over `ℤ`. -/
theorem not_formallyUnramified (d : ℤ) : ¬Algebra.FormallyUnramified ℤ (ℤ√d) := fun h ↦
  not_subsingleton _ h.subsingleton_kaehlerDifferential

/-- The action of `ℤˣ = {±1}` on `Spec ℤ√d` in which `-1` acts by conjugation
`a + b√d ↦ a - b√d`. -/
noncomputable def conjAction (d : ℤ) : ℤˣ →* Aut (Spec (.of (ℤ√d))) where
  toFun u :=
    if u = 1 then 1 else .of (Scheme.Spec.mapIso (starRingAut (R := ℤ√d)).toCommRingCatIso.op)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    simp only [Int.units_mul_self, (by decide : (-1 : ℤˣ) ≠ 1), ↓reduceIte]
    -- the spectrum of conjugation is an involution, as conjugation is
    ext1; ext1
    simp [← Spec.map_comp, ← Spec.map_id, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_id]

/-- `-1` acts on `Spec ℤ√d` by the spectrum of conjugation. -/
@[simp]
theorem conjAction_neg_one_asIso_hom (d : ℤ) :
    (conjAction d (-1)).asIso.hom = Spec.map (CommRingCat.ofHom (starRingEnd (ℤ√d))) := by
  simp [conjAction]

/-- `Spec ℤ√d → Spec ℤ` is finite, as `ℤ√d` is free of rank two over `ℤ`; in particular it is
proper. -/
instance isFinite_specAlgebraMap : IsFinite (Spec.algebraMap ℤ (ℤ√d)) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  infer_instance

/-- The point `Spec φ` moved by `-1` is the spectrum of `φ` composed with conjugation. -/
theorem specMap_comp_conjAction_neg_one {k : CommRingCat} (φ : CommRingCat.of (ℤ√d) ⟶ k) :
    Spec.map φ ≫ (conjAction d (-1)).asIso.hom =
      Spec.map (CommRingCat.ofHom (φ.hom.comp (starRingEnd (ℤ√d)))) := by
  simp [← Spec.map_comp, CommRingCat.ofHom_comp]

/-- **`Spec ℤ√d → Spec ℤ` is a Galois covering.** For `d ≠ 0`, the projection
`Spec ℤ√d → Spec ℤ` is a Galois covering with the group `ℤˣ`, acting by `Zsqrtd.conjAction`. -/
theorem isGaloisCovering_conjAction (hd : d ≠ 0) :
    TauCeti.SchemeAction.IsGaloisCovering (Spec.algebraMap ℤ (ℤ√d)) (conjAction d) where
  comp_eq u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    simp [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      RingHom.ext_int ((starRingEnd _).comp _) (algebraMap ℤ (ℤ√d))]
  surjective := (surjective_iff _).2 PrimeSpectrum.comap_surjective_of_faithfullyFlat
  existsUnique_comp_eq_of_comp_eq k _ _ x y _ := by
    obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = x := ⟨_, Spec.map_preimage x⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = y := ⟨_, Spec.map_preimage y⟩
    have hne := comp_starRingEnd_ne two_ne_zero (Int.cast_ne_zero.2 hd) φ.hom
    -- `Spec φ` moved by `-1` is not `Spec φ`
    have hφ : Spec.map φ ≫ (conjAction d (-1)).asIso.hom ≠ Spec.map φ := fun h ↦
      hne (congrArg CommRingCat.Hom.hom (Spec.map_injective
        ((specMap_comp_conjAction_neg_one φ).symm.trans h)))
    rcases eq_or_eq_comp_starRingEnd φ.hom ψ.hom with h | h
    · obtain rfl : ψ = φ := CommRingCat.hom_ext h
      refine ⟨1, by simp, fun u hu ↦ ?_⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      exacts [rfl, (hφ hu).elim]
    · have hψ : Spec.map φ ≫ (conjAction d (-1)).asIso.hom = Spec.map ψ := by
        rw [specMap_comp_conjAction_neg_one, ← h, CommRingCat.ofHom_hom]
      refine ⟨-1, hψ, fun u hu ↦ ?_⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp only [map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at hu
        exact (hφ (hψ.trans hu.symm)).elim
      · rfl

/-- **`Spec ℤ√d → Spec ℤ` is not étale**: `ℤ√d` is not formally unramified over `ℤ`. -/
theorem not_etale_specAlgebraMap (d : ℤ) : ¬Etale (Spec.algebraMap ℤ (ℤ√d)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  exact fun h ↦ not_subsingleton _ h.formallyEtale.subsingleton_kaehlerDifferential

end Zsqrtd
