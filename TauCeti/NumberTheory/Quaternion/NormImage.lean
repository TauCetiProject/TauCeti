/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.Algebra.Quaternion.Map
import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.NumberTheory.LocalField.Quaternion.NormImage
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.Quaternion.Localization

/-!
# The image of the reduced norm of a quaternion algebra over a number field

Let `F` be a number field and `a, b ∈ Fˣ`. This file determines which elements of `Fˣ` are reduced
norms of units of the quaternion algebra `ℍ[F,a,b]`, and does the same over each completion of `F`.

The reduced norm is the norm form `QuaternionAlgebra.normForm`, and its image on units is the range
of `Units.map (QuaternionAlgebra.normFormMonoidHom a 0 b)`. At a finite place and at a complex place
every nonzero element is a norm. At a real place every nonzero element is a norm when the algebra is
unramified, and exactly the positive ones are norms when it is ramified. By the theorem of
Hasse, Schilling and Maass, an element of `Fˣ` is a norm if and only if it is positive at every real
place at which the algebra is ramified.

The norm form is a nondegenerate quadratic form in four variables, so over a nonarchimedean local
field it represents every nonzero element. The Hasse–Minkowski theorem for the representation of a
scalar then leaves only the conditions at the real places.

## Main results

* `mem_range_units_map_normFormMonoidHom_iff_forall_pos_of_isRamifiedAtReal`, in the namespace
  `TauCeti.QuaternionAlgebra`:
  `c ∈ Fˣ` is the norm of a unit of `ℍ[F,a,b]` if and only if it is positive at every real place at
  which `ℍ[F,a,b]` is ramified.
* `TauCeti.QuaternionNorms.nrd_image`: the same in terms of the real embeddings of `F` and the signs
  of `a` and `b`.
* `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atFinitePlace_eq_top`,
  `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atRealPlace_eq_top`,
  `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup`: the
  image at a finite place, at an unramified real place and at a ramified real place.
* `TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_atInfinitePlace_iff`: the image
  over the completion at an infinite place, real or complex.
* `TauCeti.QuaternionAlgebra.exists_reducedTrace_eq_normForm_eq_iff_forall`: `ℍ[F,a,b]` contains an
  element of given reduced trace and reduced norm if and only if it does so at every finite and
  every real place. By `TauCeti.QuaternionAlgebra.exists_reducedTrace_eq_normForm_eq_of_forall_ne`
  a finite place at which the algebra splits can be left out.

The complex places are covered by
`TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed`,
which holds over every
algebraically closed field.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, Volume 1, second
  edition, Cambridge University Press (2023), Theorem 1.34.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 63:18 and 66:3.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] {a b : Fˣ}

/-- At a real place at which `ℍ[F,a,b]` is unramified, every nonzero real number is the norm of a
unit of the localized algebra. -/
theorem range_units_map_normFormMonoidHom_atRealPlace_eq_top
    {w : {w : InfinitePlace F // w.IsReal}} (hw : ¬IsRamifiedAtReal a b w) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (embedding_of_isReal w.property (a : F)) 0
      (embedding_of_isReal w.property (b : F)))).range = ⊤ :=
  range_units_map_normFormMonoidHom_eq_top_of_pos_or_pos
    (not_isRamifiedAtReal_iff_pos_or_pos.mp hw)

/-- At a real place at which `ℍ[F,a,b]` is ramified, the norms of the units of the localized algebra
are exactly the positive real numbers. -/
theorem range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup
    {w : {w : InfinitePlace F // w.IsReal}} (hw : IsRamifiedAtReal a b w) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (embedding_of_isReal w.property (a : F)) 0
      (embedding_of_isReal w.property (b : F)))).range = Units.posSubgroup ℝ :=
  range_units_map_normFormMonoidHom_eq_posSubgroup_of_nonpos
    (isRamifiedAtReal_iff.mp hw).1.le (isRamifiedAtReal_iff.mp hw).2.le

/-- At an infinite place `w`, a nonzero element of the completion `F_w` is the norm of a unit of
`ℍ[F_w,a,b]` exactly when it is positive or `w` is not a real place at which `ℍ[F,a,b]` is
ramified. -/
theorem mem_range_units_map_normFormMonoidHom_atInfinitePlace_iff {w : InfinitePlace F}
    {u : w.Completionˣ} :
    u ∈ (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
        (algebraMap F w.Completion (a : F)) 0 (algebraMap F w.Completion (b : F)))).range ↔
      ∀ hw : w.IsReal, IsRamifiedAtReal a b ⟨w, hw⟩ →
        0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) := by
  rcases w.isReal_or_isComplex with hw | hw
  · have he (c : F) : Completion.ringEquivRealOfIsReal hw (algebraMap F w.Completion c) =
        embedding_of_isReal hw c :=
      (Completion.ringEquivRealOfIsReal_apply ..).trans
        (Completion.extensionEmbeddingOfIsReal_algebraMap hw c)
    rw [← comap_range_units_map_normFormMonoidHom _ _ _ (Completion.ringEquivRealOfIsReal hw)
      (he _) (map_zero _) (he _), Subgroup.mem_comap, forall_prop_of_true hw]
    by_cases hr : IsRamifiedAtReal a b ⟨w, hw⟩
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup hr, Units.mem_posSubgroup,
        forall_prop_of_true hr, Units.coe_map, MonoidHom.coe_ofClass,
        Completion.ringEquivRealOfIsReal_apply]
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_top hr]
      exact iff_of_true (Subgroup.mem_top _) fun h ↦ (hr h).elim
  · rw [← comap_range_units_map_normFormMonoidHom _ _ _ (Completion.ringEquivComplexOfIsComplex hw)
      rfl (map_zero _) rfl, range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed]
    exact iff_of_true (Subgroup.mem_top _) fun h ↦ (not_isReal_iff_isComplex.mpr hw h).elim

variable [NumberField F]

/-- At every finite place `v`, ramified or not, every nonzero element of the completion `F_v` is the
norm of a unit of `ℍ[F_v,a,b]`. -/
@[simp]
theorem range_units_map_normFormMonoidHom_atFinitePlace_eq_top (a b : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (algebraMap F (v.adicCompletion F) (a : F)) 0
      (algebraMap F (v.adicCompletion F) (b : F)))).range = ⊤ := by
  let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b]
  exact range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField _ _

/-- **The norm theorem of Hasse, Schilling and Maass** for quaternion algebras. A nonzero element
`c` of a number field `F` is the reduced norm of a unit of `ℍ[F,a,b]` if and only if `c` is positive
at every real place at which `ℍ[F,a,b]` is ramified. -/
theorem mem_range_units_map_normFormMonoidHom_iff_forall_pos_of_isRamifiedAtReal {c : Fˣ} :
    c ∈ (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom (a : F) 0 (b : F))).range ↔
      ∀ w : {w : InfinitePlace F // w.IsReal},
        IsRamifiedAtReal a b w → 0 < embedding_of_isReal w.property (c : F) := by
  rw [_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff]
  refine ⟨fun ⟨x, hx⟩ w hw ↦ ?_, fun h ↦ ?_⟩
  · rw [← hx]
    obtain ⟨ha, hb⟩ := isRamifiedAtReal_iff.mp hw
    refine map_normForm_pos_of_neg _ ha hb ?_
    rintro rfl
    exact c.ne_zero (by simpa using hx.symm)
  -- By the Hasse–Minkowski theorem it is enough to represent `c` at the finite and real places.
  rw [← QuadraticMap.represents_iff, _root_.QuadraticForm.represents_iff_locallyRepresentsScalar,
    _root_.QuadraticForm.locallyRepresentsScalar_iff]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · -- The localized form is the norm form over `F_v`, where every unit is a norm.
    refine (equivalent_atFinitePlace_normForm (a : F) b v).symm.isRepresentedBy.represents ?_
    rw [← v.unitAtFinitePlace_apply c, QuadraticMap.represents_iff]
    refine (_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff _ _ _).mp ?_
    rw [range_units_map_normFormMonoidHom_atFinitePlace_eq_top a b v]
    exact Subgroup.mem_top _
  · -- The localized form is the norm form over `ℝ`, where the image of the norm is known.
    refine (equivalent_atRealPlace_normForm (a : F) b w).symm.isRepresentedBy.represents ?_
    rw [← unitAtRealPlace_apply w c, QuadraticMap.represents_iff]
    refine (_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff _ _ _).mp ?_
    by_cases hw : IsRamifiedAtReal a b w
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup hw, Units.mem_posSubgroup,
        unitAtRealPlace_apply]
      exact h w hw
    · rw [range_units_map_normFormMonoidHom_atRealPlace_eq_top hw]
      exact Subgroup.mem_top _

section TraceNorm

open _root_.QuaternionAlgebra

omit [NumberField F] in
/-- The criterion for an element of given reduced trace and reduced norm, after a base change
`f : F → K`. -/
private theorem represents_comp_iff_exists {K : Type*} [Field K] [NeZero (2 : K)] (f : F →+* K)
    (a b t n : F) :
    (QuadraticMap.weightedSumSquares K fun i ↦ f (![-a, -b, a * b] i)).Represents
        (f (n - t ^ 2 / 4)) ↔
      ∃ x : ℍ[K,f a,f b], reducedTrace _ 0 _ x = f t ∧ normForm _ 0 _ x = f n := by
  rw [exists_reducedTrace_eq_normForm_eq_iff_represents]
  have h : (fun i ↦ f (![-a, -b, a * b] i)) = ![-f a, -f b, f a * f b] := by
    ext i
    fin_cases i <;> simp
  rw [h, map_sub, map_div₀, map_pow, map_ofNat]

/-- **The local-global principle for the reduced characteristic polynomial.** For a number field `F`
and `a, b, t, n ∈ F`, the algebra `ℍ[F,a,b]` contains an element of reduced trace `t` and reduced
norm `n` if and only if it contains one at every finite and every real place. -/
theorem exists_reducedTrace_eq_normForm_eq_iff_forall (a b t n : F) :
    (∃ x : ℍ[F,a,b], reducedTrace a 0 b x = t ∧ normForm a 0 b x = n) ↔
      (∀ v : HeightOneSpectrum (𝓞 F),
        ∃ x : ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b],
          reducedTrace _ 0 _ x = algebraMap F _ t ∧ normForm _ 0 _ x = algebraMap F _ n) ∧
      ∀ w : {w : InfinitePlace F // w.IsReal},
        ∃ x : ℍ[ℝ,embedding_of_isReal w.property a,embedding_of_isReal w.property b],
          reducedTrace _ 0 _ x = embedding_of_isReal w.property t ∧
            normForm _ 0 _ x = embedding_of_isReal w.property n := by
  rw [exists_reducedTrace_eq_normForm_eq_iff_represents,
    _root_.QuadraticForm.represents_iff_locallyRepresentsScalar,
    _root_.QuadraticForm.locallyRepresentsScalar_weightedSumSquares_iff_of_ringEquiv
      (fun v ↦ .refl _)]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun w ↦ ?_)
  · have : NeZero (2 : v.adicCompletion F) := ⟨two_ne_zero⟩
    simpa only [RingEquiv.refl_apply] using
      represents_comp_iff_exists (algebraMap F (v.adicCompletion F)) a b t n
  · exact represents_comp_iff_exists (InfinitePlace.embedding_of_isReal w.property) a b t n

/-- For a number field `F` and `a, b, t, n ∈ F`, the algebra `ℍ[F,a,b]` contains an element of
reduced trace `t` and reduced norm `n` if it contains one over the completion at every real place
and at every finite place other than a given one, `v₀`, at which it splits. -/
theorem exists_reducedTrace_eq_normForm_eq_of_forall_ne {a b t n : F}
    {v₀ : HeightOneSpectrum (𝓞 F)}
    (e : ℍ[v₀.adicCompletion F,algebraMap F _ a,algebraMap F _ b] ≃ₐ[v₀.adicCompletion F]
      Matrix (Fin 2) (Fin 2) (v₀.adicCompletion F))
    (hfin : ∀ v ≠ v₀, ∃ x : ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b],
      reducedTrace _ 0 _ x = algebraMap F _ t ∧ normForm _ 0 _ x = algebraMap F _ n)
    (hinf : ∀ w : InfinitePlace F, w.IsReal →
      ∃ x : ℍ[w.Completion,algebraMap F _ a,algebraMap F _ b],
        reducedTrace _ 0 _ x = algebraMap F _ t ∧ normForm _ 0 _ x = algebraMap F _ n) :
    ∃ x : ℍ[F,a,b], reducedTrace a 0 b x = t ∧ normForm a 0 b x = n := by
  refine (exists_reducedTrace_eq_normForm_eq_iff_forall a b t n).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · obtain rfl | hv := eq_or_ne v v₀
    · exact exists_reducedTrace_eq_normForm_eq_of_algEquiv_matrix e _ _
    · exact hfin v hv
  · obtain ⟨x, ht, hn⟩ := hinf w w.property
    let f : w.val.Completion →+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal w.property
    have he (c : F) : f (algebraMap F w.val.Completion c) =
        InfinitePlace.embedding_of_isReal w.property c :=
      (InfinitePlace.Completion.ringEquivRealOfIsReal_apply ..).trans
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap w.property c)
    exact ⟨map _ 0 _ f (he _) (map_zero _) (he _) x, by rw [reducedTrace_map, ht, he],
      by rw [normForm_map, hn, he]⟩

end TraceNorm

end TauCeti.QuaternionAlgebra

namespace TauCeti.QuaternionNorms

/-- **The norm theorem of Hasse, Schilling and Maass** for quaternion algebras, in terms of real
embeddings. For nonzero `a` and `b` in a number field `F`, a nonzero element `c` is the reduced norm
of a unit of `ℍ[F,a,b]` if and only if `τ c` is positive for every real embedding `τ` for which
`τ a` and `τ b` are negative. These are the real embeddings at which `ℍ[F,a,b]` is ramified. -/
theorem nrd_image {F : Type*} [Field F] [NumberField F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : F} (hc : c ≠ 0) :
    (∃ x : ℍ[F,a,b]ˣ, _root_.QuaternionAlgebra.normForm a 0 b (x : ℍ[F,a,b]) = c) ↔
      ∀ τ : F →+* ℝ, τ a < 0 → τ b < 0 → 0 < τ c := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ τ hτa hτb
    exact QuaternionAlgebra.map_normForm_pos_of_neg τ hτa hτb x.ne_zero
  · lift a to Fˣ using ha.isUnit
    lift b to Fˣ using hb.isUnit
    lift c to Fˣ using hc.isUnit
    obtain ⟨x, hx⟩ :=
      QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff_forall_pos_of_isRamifiedAtReal.mpr
        fun w hw ↦ h _ (QuaternionAlgebra.isRamifiedAtReal_iff.mp hw).1
          (QuaternionAlgebra.isRamifiedAtReal_iff.mp hw).2
    exact ⟨x, by simpa using congrArg Units.val hx⟩

end TauCeti.QuaternionNorms
