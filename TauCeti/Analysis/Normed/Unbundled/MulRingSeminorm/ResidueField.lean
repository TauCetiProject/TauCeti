/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing

import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The completed residue field of a multiplicative seminorm

A multiplicative seminorm `p` on a commutative ring `R` vanishes on a prime ideal, its kernel
`MulRingSeminorm.ker p`. It descends to an absolute value on `R ⧸ p.ker`
(`MulRingSeminorm.kerLift`), which extends to the fraction field of `R ⧸ p.ker`. The completion of
that valued field is the *completed residue field* `MulRingSeminorm.ResidueField p`, a complete
normed field with a ring homomorphism `MulRingSeminorm.residueMap p : R →+* p.ResidueField` that
realizes `p`: `‖p.residueMap a‖ = p a`.

For a point `x` of the Berkovich spectrum of a seminormed ring, this is the completed residue field
`ℋ(x)` of Berkovich, through which statements about a point are reduced to statements about a
complete valued field. No completeness of `R` and no nonarchimedean hypothesis is assumed: for the
usual absolute value on `ℤ`, for instance, the completed residue field is the completion `ℝ` of
`ℚ`.

## Main definitions and results

* `MulRingSeminorm.ker`: the prime ideal of elements of seminorm zero.
* `MulRingSeminorm.kerLift`: the induced absolute value on `R ⧸ p.ker`.
* `MulRingSeminorm.ResidueField`, `MulRingSeminorm.residueMap`: the completed residue field and
  the map into it, with `MulRingSeminorm.norm_residueMap` and
  `MulRingSeminorm.ker_residueMap`.
* `MulRingSeminorm.isUltrametricDist_residueField`: the residue field of a nonarchimedean
  seminorm is ultrametric.
* `MulRingSeminorm.denseRange_residueMap_div`: the quotients `p.residueMap a / p.residueMap b`,
  that is the fraction field of `R ⧸ p.ker`, are dense.
* `MulRingSeminorm.residueFieldLift`: universal property. A ring homomorphism `φ` from `R` to a
  complete normed field with `‖φ a‖ = p a` extends to an isometric embedding of the residue field
  (`MulRingSeminorm.norm_residueFieldLift`), uniquely among continuous ring homomorphisms
  (`MulRingSeminorm.eq_residueFieldLift`, from `MulRingSeminorm.ringHom_ext`).
* `MulRingSeminorm.residueFieldMap`: a ring homomorphism `f : R →+* S` with `q ∘ f = p` induces an
  isometric embedding `p.ResidueField →+* q.ResidueField`, compatibly with identities and
  composites.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.2.
* J. Poineau and D. Turchetti, *Berkovich curves and Schottky uniformization I*,
  Definition I.2.1 and Lemma I.2.5.
* M. Temkin, *Introduction to Berkovich analytic spaces*, §2.2.2.
-/

public section

open Topology

namespace MulRingSeminorm

variable {R : Type*} [CommRing R] (p : MulRingSeminorm R)

/-- The kernel of a multiplicative seminorm `p`: the ideal of elements `a` with `p a = 0`. It is
prime (`MulRingSeminorm.isPrime_ker`). -/
def ker : Ideal R where
  carrier := {a | p a = 0}
  zero_mem' := map_zero p
  add_mem' {a b} (ha : p a = 0) (hb : p b = 0) :=
    le_antisymm (by simpa [ha, hb] using map_add_le_add p a b) (apply_nonneg p _)
  smul_mem' c a ha := by simp_all [smul_eq_mul]

@[simp]
theorem mem_ker {a : R} : a ∈ p.ker ↔ p a = 0 :=
  Iff.rfl

instance isPrime_ker : p.ker.IsPrime where
  ne_top' h := by simpa using (p.mem_ker).mp (h ▸ Submodule.mem_top : (1 : R) ∈ p.ker)
  mem_or_mem' {a b} h := by simpa using h

theorem apply_eq_of_sub_mem_ker {a b : R} (h : a - b ∈ p.ker) : p a = p b :=
  sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    (abs_sub_map_le_sub p a b).trans_eq ((p.mem_ker).mp h)

/-- The absolute value on `R ⧸ p.ker` induced by a multiplicative seminorm `p`. -/
noncomputable def kerLift : AbsoluteValue (R ⧸ p.ker) ℝ where
  toFun := Quotient.lift p fun _ _ h ↦ (p.apply_eq_of_sub_mem_ker <| by
    simpa [neg_add_eq_sub] using QuotientAddGroup.leftRel_apply.mp h).symm
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    exact map_mul p a b
  nonneg' := by
    rintro ⟨a⟩
    exact apply_nonneg p a
  eq_zero' := by
    rintro ⟨a⟩
    exact (p.mem_ker).symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  add_le' := by
    rintro ⟨a⟩ ⟨b⟩
    exact map_add_le_add p a b

@[simp]
theorem kerLift_mk (a : R) : p.kerLift (Ideal.Quotient.mk p.ker a) = p a :=
  (rfl)

/-- The absolute value on the fraction field of `R ⧸ p.ker` extending `p.kerLift`. -/
private noncomputable abbrev fractionAbs : AbsoluteValue (FractionRing (R ⧸ p.ker)) ℝ :=
  TauCeti.fractionRingAbsoluteValue _ p.kerLift

/-- The completed residue field of a multiplicative seminorm `p` on `R`: the completion of the
fraction field of `R ⧸ p.ker` for the absolute value induced by `p`. It is a complete normed field,
and `p` is the norm of its image under `MulRingSeminorm.residueMap`. -/
def ResidueField : Type _ :=
  (TauCeti.fractionRingAbsoluteValue (FractionRing (R ⧸ p.ker)) p.kerLift).Completion

noncomputable instance : NormedField p.ResidueField :=
  inferInstanceAs <| NormedField
    (TauCeti.fractionRingAbsoluteValue (FractionRing (R ⧸ p.ker)) p.kerLift).Completion

instance : CompleteSpace p.ResidueField :=
  inferInstanceAs <| CompleteSpace
    (TauCeti.fractionRingAbsoluteValue (FractionRing (R ⧸ p.ker)) p.kerLift).Completion

/-! The norm, topology and field operations of `p.ResidueField` are by definition those of the
completion `(fractionAbs p).Completion`. The private lemmas below are stated for that completion
and transferred to `p.ResidueField` by unfolding `MulRingSeminorm.ResidueField`; this happens only
in this file, and the public API does not depend on the definition. -/

/-- The map from the fraction field of `R ⧸ p.ker` to its completion. -/
private noncomputable abbrev fractionMap :
    FractionRing (R ⧸ p.ker) →+* (fractionAbs p).Completion :=
  algebraMap (FractionRing (R ⧸ p.ker)) (fractionAbs p).Completion

private theorem fractionMap_ofAbs (w : WithAbs (fractionAbs p)) :
    p.fractionMap (WithAbs.ofAbs w) = (w : (fractionAbs p).Completion) := by
  rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply, WithAbs.toAbs_ofAbs]

private theorem norm_fractionMap (z : FractionRing (R ⧸ p.ker)) :
    ‖p.fractionMap z‖ = fractionAbs p z := by
  rw [← WithAbs.ofAbs_toAbs (fractionAbs p) z, fractionMap_ofAbs,
    AbsoluteValue.Completion.norm_coe]

private theorem denseRange_fractionMap : DenseRange p.fractionMap :=
  Dense.mono (by rintro _ ⟨w, rfl⟩; exact ⟨_, p.fractionMap_ofAbs w⟩)
    (AbsoluteValue.Completion.denseRange_coe (fractionAbs p))

/-- The canonical ring homomorphism from `R` to its completed residue field at `p`. -/
noncomputable def residueMap : R →+* p.ResidueField :=
  p.fractionMap.comp ((algebraMap (R ⧸ p.ker) (FractionRing (R ⧸ p.ker))).comp
    (Ideal.Quotient.mk p.ker))

/-- The residue map realizes the seminorm: `p` is the norm of the image in the residue field. -/
@[simp]
theorem norm_residueMap (a : R) : ‖p.residueMap a‖ = p a :=
  (p.norm_fractionMap (algebraMap _ _ (Ideal.Quotient.mk p.ker a))).trans <| by
    rw [fractionAbs, TauCeti.fractionRingAbsoluteValue_algebraMap, kerLift_mk]

@[simp]
theorem ker_residueMap : RingHom.ker p.residueMap = p.ker := by
  ext a
  simp [← norm_eq_zero (a := p.residueMap a)]

/-- The quotients `p.residueMap a / p.residueMap b`, which form the image of the fraction field of
`R ⧸ p.ker`, are dense in the completed residue field. -/
theorem denseRange_residueMap_div :
    DenseRange fun c : R × R ↦ p.residueMap c.1 / p.residueMap c.2 := by
  refine Dense.mono ?_ p.denseRange_fractionMap
  rintro _ ⟨z, rfl⟩
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p.ker) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨(a, b), (map_div₀ p.fractionMap _ _).symm⟩

/-- Two continuous ring homomorphisms out of the completed residue field into a Hausdorff
topological semiring agree as soon as they agree on the image of `R`. -/
theorem ringHom_ext {S : Type*} [Semiring S] [TopologicalSpace S] [T2Space S]
    {f g : p.ResidueField →+* S} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f (p.residueMap a) = g (p.residueMap a)) : f = g := by
  refine RingHom.ext (congrFun ((p.denseRange_residueMap_div).equalizer hf hg (funext ?_)))
  rintro ⟨a, b⟩
  simp [div_eq_mul_inv, h, eq_on_inv₀ f g (h b)]

/-- The absolute value induced on `R ⧸ p.ker` by a nonarchimedean seminorm is nonarchimedean. -/
theorem isNonarchimedean_kerLift (hp : IsNonarchimedean p) : IsNonarchimedean p.kerLift := by
  rintro ⟨a⟩ ⟨b⟩
  exact hp a b

private theorem isUltrametricDist_completion (hp : IsNonarchimedean p) :
    IsUltrametricDist (fractionAbs p).Completion :=
  have : IsUltrametricDist (WithAbs (fractionAbs p)) :=
    (TauCeti.isNonarchimedean_fractionRingAbsoluteValue _ _
      (p.isNonarchimedean_kerLift hp)).isUltrametricDist_withAbs
  ⟨fun x y z ↦ by
    simpa only [(AbsoluteValue.Completion.isometry_toCompletion (fractionAbs p)).dist_eq] using
      dist_triangle_max x.toCompletion y.toCompletion z.toCompletion⟩

/-- The completed residue field of a nonarchimedean seminorm is an ultrametric field. -/
theorem isUltrametricDist_residueField (hp : IsNonarchimedean p) :
    IsUltrametricDist p.ResidueField :=
  p.isUltrametricDist_completion hp

section Lift

variable {L : Type*} [NormedField L] (φ : R →+* L) (hφ : ∀ a, ‖φ a‖ = p a)

include hφ in
private theorem map_eq_zero_of_mem_ker : ∀ a ∈ p.ker, φ a = 0 := fun a ha ↦ by
  simpa [← norm_eq_zero (a := φ a), hφ] using ha

/-- The ring homomorphism `R ⧸ p.ker →+* L` induced by `φ`. -/
private noncomputable def quotientLift : R ⧸ p.ker →+* L :=
  Ideal.Quotient.lift p.ker φ (p.map_eq_zero_of_mem_ker φ hφ)

private theorem norm_quotientLift (u : R ⧸ p.ker) : ‖p.quotientLift φ hφ u‖ = p.kerLift u := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [quotientLift, Ideal.Quotient.lift_mk, hφ, kerLift_mk]

private theorem injective_quotientLift : Function.Injective (p.quotientLift φ hφ) :=
  (injective_iff_map_eq_zero _).mpr fun u hu ↦
    p.kerLift.eq_zero.mp <| by rw [← p.norm_quotientLift φ hφ, hu, norm_zero]

/-- The field embedding of the fraction field of `R ⧸ p.ker` into `L` induced by `φ`. -/
private noncomputable def fractionLift : FractionRing (R ⧸ p.ker) →+* L :=
  IsFractionRing.lift (p.injective_quotientLift φ hφ)

private theorem norm_fractionLift (z : FractionRing (R ⧸ p.ker)) :
    ‖p.fractionLift φ hφ z‖ = fractionAbs p z := by
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p.ker) z
  simp [fractionLift, fractionAbs, norm_quotientLift]

/-- `p.fractionLift φ hφ` on the valued field `WithAbs (fractionAbs p)`, where it is isometric. -/
private noncomputable abbrev withAbsLift : WithAbs (fractionAbs p) →+* L :=
  (p.fractionLift φ hφ).comp (WithAbs.equiv (fractionAbs p)).toRingHom

private theorem isometry_withAbsLift : Isometry (p.withAbsLift φ hφ) :=
  AddMonoidHomClass.isometry_of_norm _ fun w ↦ (p.norm_fractionLift φ hφ _).trans
    (WithAbs.norm_eq_apply_ofAbs _ w).symm

variable [CompleteSpace L]

/-- The extension of `p.withAbsLift φ hφ` to the completion. -/
private noncomputable abbrev completionLift : (fractionAbs p).Completion →+* L :=
  (UniformSpace.Completion.extensionHom (p.withAbsLift φ hφ)
    (p.isometry_withAbsLift φ hφ).continuous).comp AbsoluteValue.Completion.toCompletion

private theorem completionLift_coe (w : WithAbs (fractionAbs p)) :
    p.completionLift φ hφ w = p.withAbsLift φ hφ w := by
  simp [UniformSpace.Completion.extensionHom_coe]

private theorem continuous_completionLift : Continuous (p.completionLift φ hφ) :=
  UniformSpace.Completion.continuous_extension.comp
    (AbsoluteValue.Completion.continuous_toCompletion _)

private theorem norm_completionLift (z : (fractionAbs p).Completion) :
    ‖p.completionLift φ hφ z‖ = ‖z‖ := by
  induction z using AbsoluteValue.Completion.induction_on with
  | hp => exact isClosed_eq ((p.continuous_completionLift φ hφ).norm) continuous_norm
  | ih w =>
    rw [completionLift_coe, AbsoluteValue.Completion.norm_coe]
    exact (p.isometry_withAbsLift φ hφ).norm_map_of_map_zero (map_zero _) w

/-- **Universal property of the completed residue field.** A ring homomorphism `φ` from `R` to a
complete normed field `L` with `‖φ a‖ = p a` for all `a` extends along `p.residueMap` to a ring
homomorphism `p.ResidueField →+* L` (`MulRingSeminorm.residueFieldLift_residueMap`). The extension
is isometric (`MulRingSeminorm.norm_residueFieldLift`), and it is the only continuous ring
homomorphism extending `φ` (`MulRingSeminorm.eq_residueFieldLift`). -/
noncomputable def residueFieldLift : p.ResidueField →+* L :=
  p.completionLift φ hφ

@[simp]
theorem residueFieldLift_residueMap (a : R) :
    p.residueFieldLift φ hφ (p.residueMap a) = φ a := by
  have h := p.completionLift_coe φ hφ (WithAbs.toAbs _ (algebraMap _ _ (Ideal.Quotient.mk p.ker a)))
  rw [← fractionMap_ofAbs, WithAbs.ofAbs_toAbs] at h
  refine h.trans ?_
  simp [fractionLift, quotientLift]

@[simp]
theorem norm_residueFieldLift (z : p.ResidueField) : ‖p.residueFieldLift φ hφ z‖ = ‖z‖ :=
  p.norm_completionLift φ hφ z

theorem isometry_residueFieldLift : Isometry (p.residueFieldLift φ hφ) :=
  AddMonoidHomClass.isometry_of_norm _ (p.norm_residueFieldLift φ hφ)

/-- A continuous ring homomorphism extending `φ` is `p.residueFieldLift φ hφ`. -/
theorem eq_residueFieldLift {g : p.ResidueField →+* L} (hg : Continuous g)
    (h : ∀ a, g (p.residueMap a) = φ a) : g = p.residueFieldLift φ hφ :=
  p.ringHom_ext hg (p.isometry_residueFieldLift φ hφ).continuous fun a ↦ by simp [h]

end Lift

section Map

variable {p} {S T : Type*} [CommRing S] [CommRing T] {q : MulRingSeminorm S}
  {r : MulRingSeminorm T}

/-- A ring homomorphism `f : R →+* S` with `q ∘ f = p` induces an isometric embedding
`p.ResidueField →+* q.ResidueField` of completed residue fields
(`MulRingSeminorm.residueFieldMap_residueMap`, `MulRingSeminorm.norm_residueFieldMap`). -/
noncomputable def residueFieldMap (f : R →+* S) (hf : ∀ a, q (f a) = p a) :
    p.ResidueField →+* q.ResidueField :=
  p.residueFieldLift (q.residueMap.comp f) (by simp [hf])

@[simp]
theorem residueFieldMap_residueMap (f : R →+* S) (hf : ∀ a, q (f a) = p a) (a : R) :
    residueFieldMap f hf (p.residueMap a) = q.residueMap (f a) :=
  p.residueFieldLift_residueMap _ _ a

@[simp]
theorem norm_residueFieldMap (f : R →+* S) (hf : ∀ a, q (f a) = p a) (z : p.ResidueField) :
    ‖residueFieldMap f hf z‖ = ‖z‖ :=
  p.norm_residueFieldLift _ _ z

theorem isometry_residueFieldMap (f : R →+* S) (hf : ∀ a, q (f a) = p a) :
    Isometry (residueFieldMap f hf) :=
  p.isometry_residueFieldLift _ _

@[simp]
theorem residueFieldMap_id :
    residueFieldMap (RingHom.id R) (fun _ ↦ rfl) = RingHom.id p.ResidueField :=
  (p.eq_residueFieldLift _ _ continuous_id fun _ ↦ rfl).symm

theorem residueFieldMap_comp (g : S →+* T) (f : R →+* S) (hg : ∀ b, r (g b) = q b)
    (hf : ∀ a, q (f a) = p a) :
    residueFieldMap (g.comp f) (fun a ↦ (hg (f a)).trans (hf a)) =
      (residueFieldMap g hg).comp (residueFieldMap f hf) :=
  (p.eq_residueFieldLift _ _ ((isometry_residueFieldMap g hg).continuous.comp
    (isometry_residueFieldMap f hf).continuous) fun a ↦ by simp).symm

end Map

end MulRingSeminorm
