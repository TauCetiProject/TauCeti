/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.Algebra.Quaternion.Map
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.Quaternion.NormImage
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.Henselian.BinaryForm

/-!
# The ideles that are reduced norms from an adelic quaternion algebra

Let `F` be a number field and let `a, b ∈ Fˣ`. An idele of `F` is the reduced norm of a unit of
`ℍ[𝔸_F,a,b]` exactly when it is positive at every real place at which `ℍ[F,a,b]` is ramified
(`TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_adeleRing_iff`). There is no
condition at the finite places: every finite idele is a reduced norm
(`TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_finiteAdeleRing_eq_top`).

Every component of the idele is a local reduced norm, and the point is to choose local solutions
that are integral at almost all places. At a finite place where `2`, `a` and the idele `u` are
units, the equation `x² - a y² = u` has a solution in the local integers by Hensel's lemma, and
`x + y i` has reduced norm `u`.

## References

* M.-F. Vignéras, *Arithmétique des algèbres de quaternions*, LNM 800, Springer (1980),
  Chapter III, §§1, 4.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F]

/-- Reduced norms are compatible with a coefficient map that carries the coordinates of `q` to those
of `q'`. -/
private theorem map_normForm_eq {R S : Type*} [CommRing R] [CommRing S] {a b c : R} {a' b' c' : S}
    (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c') (q : ℍ[R,a,b,c])
    (q' : ℍ[S,a',b',c']) (h₁ : f q.re = q'.re) (h₂ : f q.imI = q'.imI) (h₃ : f q.imJ = q'.imJ)
    (h₄ : f q.imK = q'.imK) : f (normForm a b c q) = normForm a' b' c' q' := by
  subst ha hb hc
  simp [normForm_apply_coordinates, ← h₁, ← h₂, ← h₃, ← h₄]

/-- A reduced norm equation can be solved after transport along an isomorphism of the
coefficients. -/
private theorem exists_normForm_eq_of_ringEquiv {K L : Type*} [CommRing K] [CommRing L]
    (e : K ≃+* L) {a b : K} {u : Kˣ}
    (h : Units.map (e : K →* L) u ∈ (Units.map (normFormMonoidHom (e a) 0 (e b))).range) :
    ∃ q, normForm a 0 b q = u := by
  obtain ⟨q, hq⟩ := (mem_range_units_map_normFormMonoidHom_iff _ _ _).mp h
  refine ⟨map _ _ _ (e.symm : L →+* K) (by simp) (map_zero _) (by simp) q, ?_⟩
  rw [normForm_map, hq]
  exact e.symm_apply_apply _

/-- At an infinite place, a unit that is positive if the place is real and ramified is a reduced
norm. -/
private theorem exists_normForm_eq_atInfinitePlace {a b : Fˣ} {w : InfinitePlace F}
    (u : w.Completionˣ) (hu : ∀ hw : w.IsReal, IsRamifiedAtReal a b ⟨w, hw⟩ →
      0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)) :
    ∃ q, normForm (algebraMap F w.Completion (a : F)) 0 (algebraMap F w.Completion (b : F)) q =
      u := by
  rcases w.isReal_or_isComplex with hw | hw
  · refine exists_normForm_eq_of_ringEquiv (Completion.ringEquivRealOfIsReal hw) ?_
    have he (c : F) : Completion.ringEquivRealOfIsReal hw (algebraMap F w.Completion c) =
        embedding_of_isReal hw c := Completion.extensionEmbeddingOfIsReal_algebraMap hw c
    rw [he, he]
    by_cases hr : IsRamifiedAtReal a b ⟨w, hw⟩
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup hr, Units.mem_posSubgroup]
      exact hu hw hr
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_top hr]
      exact Subgroup.mem_top _
  · refine exists_normForm_eq_of_ringEquiv (Completion.ringEquivComplexOfIsComplex hw) ?_
    rw [range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed]
    exact Subgroup.mem_top _

variable [NumberField F]

/-- At a finite place every unit is a reduced norm, and of an integral quaternion if `2`, `a` and
the unit itself have valuation `1`. -/
private theorem exists_normForm_eq_atFinitePlace (a b : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    ∃ q, normForm (algebraMap F (v.adicCompletion F) (a : F)) 0
        (algebraMap F (v.adicCompletion F) (b : F)) q = u ∧
      (Valued.v (algebraMap F (v.adicCompletion F) (2 : F)) = 1 →
        Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1 →
        Valued.v (u : v.adicCompletion F) = 1 →
        q.re ∈ v.adicCompletionIntegers F ∧ q.imI ∈ v.adicCompletionIntegers F ∧
        q.imJ ∈ v.adicCompletionIntegers F ∧ q.imK ∈ v.adicCompletionIntegers F) := by
  by_cases h : Valued.v (algebraMap F (v.adicCompletion F) (2 : F)) = 1 ∧
      Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1 ∧
      Valued.v (u : v.adicCompletion F) = 1
  · obtain ⟨h2, ha, hu⟩ := h
    have hunit (x : v.adicCompletion F) (hx : Valued.v x = 1) :
        IsUnit (⟨x, hx.le⟩ : v.adicCompletionIntegers F) :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)).mpr hx
    have h2' : (⟨_, h2.le⟩ : v.adicCompletionIntegers F) = 2 :=
      Subtype.ext (map_ofNat (algebraMap F (v.adicCompletion F)) 2)
    -- Hensel's lemma solves `x² - a y² = u` in the local integers.
    obtain ⟨x, y, hxy⟩ := exists_mul_sq_add_mul_sq_eq_of_isUnit (R := v.adicCompletionIntegers F)
      (h2' ▸ hunit _ h2) isUnit_one (hunit _ ha).neg (hunit _ hu)
    refine ⟨⟨x, y, 0, 0⟩, ?_, fun _ _ _ ↦ ⟨x.property, y.property, zero_mem _, zero_mem _⟩⟩
    have := congrArg Subtype.val hxy
    simp [normForm_apply_coordinates] at this ⊢
    linear_combination this
  · obtain ⟨q, hq⟩ := (mem_range_units_map_normFormMonoidHom_iff _ _ _).mp
      (range_units_map_normFormMonoidHom_atFinitePlace_eq_top a b v ▸ Subgroup.mem_top u)
    exact ⟨q, hq, fun h2 ha hu ↦ (h ⟨h2, ha, hu⟩).elim⟩

/-- **Every finite idele is a reduced norm**: over the finite adele ring of a number field `F`, the
reduced norm `ℍ[𝔸_F^∞,a,b]ˣ → (𝔸_F^∞)ˣ` is surjective for all `a, b ∈ Fˣ`. -/
theorem range_units_map_normFormMonoidHom_finiteAdeleRing_eq_top (a b : Fˣ) :
    (Units.map (normFormMonoidHom (algebraMap F (FiniteAdeleRing (𝓞 F) F) (a : F)) 0
      (algebraMap F (FiniteAdeleRing (𝓞 F) F) (b : F)))).range = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ (mem_range_units_map_normFormMonoidHom_iff _ _ _).mpr ?_
  let u' (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F)ˣ :=
    Units.map (FiniteAdeleRing.proj F v : FiniteAdeleRing (𝓞 F) F →* v.adicCompletion F) u
  have hu' (v : HeightOneSpectrum (𝓞 F)) :
      (u' v : v.adicCompletion F) = (u : FiniteAdeleRing (𝓞 F) F) v :=
    FiniteAdeleRing.proj_apply v _
  choose q hq hint using fun v ↦ exists_normForm_eq_atFinitePlace a b v (u' v)
  have hev (c : Fˣ) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      Valued.v (algebraMap F (v.adicCompletion F) (c : F)) = 1 := by
    filter_upwards [FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one
      (Units.map (algebraMap F (FiniteAdeleRing (𝓞 F) F) : F →* FiniteAdeleRing (𝓞 F) F) c)]
      with v hv
    rwa [Units.coe_map, MonoidHom.coe_ofClass,
      FiniteAdeleRing.algebraMap_apply_eq_algebraMap] at hv
  -- The local solutions are integral at almost all places, so they assemble to a finite adele.
  have H := ((hev (Units.mk0 2 two_ne_zero)).and ((hev a).and
    (FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one u))).mono
      fun v h ↦ hint v h.1 h.2.1 ((congrArg Valued.v (hu' v)).trans h.2.2)
  refine ⟨⟨⟨fun v ↦ (q v).re, H.mono fun _ h ↦ h.1⟩, ⟨fun v ↦ (q v).imI, H.mono fun _ h ↦ h.2.1⟩,
    ⟨fun v ↦ (q v).imJ, H.mono fun _ h ↦ h.2.2.1⟩,
    ⟨fun v ↦ (q v).imK, H.mono fun _ h ↦ h.2.2.2⟩⟩, FiniteAdeleRing.ext _ fun v ↦ ?_⟩
  rw [← hu', ← hq v, ← FiniteAdeleRing.proj_apply]
  exact map_normForm_eq (FiniteAdeleRing.proj F v : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F)
    (AlgHomClass.commutes (FiniteAdeleRing.proj F v) _) (map_zero _)
    (AlgHomClass.commutes (FiniteAdeleRing.proj F v) _) _ (q v) (FiniteAdeleRing.proj_apply v _)
    (FiniteAdeleRing.proj_apply v _) (FiniteAdeleRing.proj_apply v _)
    (FiniteAdeleRing.proj_apply v _)

/-- **The adelic norm theorem for quaternion algebras.** An idele `u` of a number field `F` is the
reduced norm of a unit of `ℍ[𝔸_F,a,b]` if and only if it is positive at every real place at which
`ℍ[F,a,b]` is ramified. -/
theorem mem_range_units_map_normFormMonoidHom_adeleRing_iff {a b : Fˣ} {u : 𝔸[F]ˣ} :
    u ∈ (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] (a : F)) 0
        (algebraMap F 𝔸[F] (b : F)))).range ↔
      ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        0 < Completion.extensionEmbeddingOfIsReal w.property ((u : 𝔸[F]).1 w) := by
  let f (w : InfinitePlace F) : 𝔸[F] →+* w.Completion := AdeleRing.infiniteProj F w
  have hf (w : InfinitePlace F) (c : F) : f w (algebraMap F 𝔸[F] c) = algebraMap F w.Completion c :=
    AlgHomClass.commutes (AdeleRing.infiniteProj F w) c
  have hfa (w : InfinitePlace F) (t : 𝔸[F]) : f w t = t.1 w := AdeleRing.infiniteProj_apply w t
  refine ⟨?_, fun h ↦ (mem_range_units_map_normFormMonoidHom_iff _ _ _).mpr ?_⟩
  · rintro ⟨x, rfl⟩ w hw
    -- Read the unit `x` at the place `w`, where the norm form is positive definite.
    let y := Units.map (map _ _ _ (f w) (hf w a) (map_zero _) (hf w b)).toMonoidHom x
    obtain ⟨ha, hb⟩ := isRamifiedAtReal_iff.mp hw
    have := map_normForm_pos_of_neg (Completion.extensionEmbeddingOfIsReal w.property)
      (by rwa [Completion.extensionEmbeddingOfIsReal_algebraMap])
      (by rwa [Completion.extensionEmbeddingOfIsReal_algebraMap]) y.ne_zero
    rw [← hfa, Units.coe_map, normFormMonoidHom_apply]
    exact normForm_map _ _ _ (f w) (hf w a) (map_zero _) (hf w b) _ ▸ this
  · choose q hq using fun w : InfinitePlace F ↦ exists_normForm_eq_atInfinitePlace
      (Units.map (f w : 𝔸[F] →* w.Completion) u) fun hw hr ↦ by
        rw [Units.coe_map, MonoidHom.coe_ofClass, hfa]
        exact h ⟨w, hw⟩ hr
    let s : 𝔸[F] →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd _ _
    obtain ⟨r, hr⟩ := (mem_range_units_map_normFormMonoidHom_iff _ _ _).mp
      (range_units_map_normFormMonoidHom_finiteAdeleRing_eq_top a b ▸ Subgroup.mem_top
        (Units.map (s : 𝔸[F] →* FiniteAdeleRing (𝓞 F) F) u))
    refine ⟨⟨(fun w ↦ (q w).re, r.re), (fun w ↦ (q w).imI, r.imI), (fun w ↦ (q w).imJ, r.imJ),
      (fun w ↦ (q w).imK, r.imK)⟩, Prod.ext (funext fun w ↦ ?_) ?_⟩
    · rw [← hfa, ← hfa]
      exact (map_normForm_eq (f w) (hf w a) (map_zero _) (hf w b) _ (q w) (hfa w _) (hfa w _)
        (hfa w _) (hfa w _)).trans (hq w)
    · exact (map_normForm_eq s rfl rfl rfl _ r rfl rfl rfl rfl).trans hr

end TauCeti.QuaternionAlgebra
