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
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker

import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.Topology.Algebra.Field

/-!
# The completed residue field of a multiplicative seminorm

A multiplicative seminorm `p` on a commutative ring `R` descends to an absolute value
`MulRingSeminorm.kerLift p` on the domain `R ⧸ p.ker` (see
`TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker`), which extends to the fraction field of
`R ⧸ p.ker`. The completion of that valued field is the *completed residue field*
`MulRingSeminorm.ResidueField p`, a complete normed field with a ring homomorphism
`MulRingSeminorm.residueMap p : R →+* p.ResidueField` that realizes `p`: `‖p.residueMap a‖ = p a`.

For a point `x` of the Berkovich spectrum of a seminormed ring, this is the completed residue field
`ℋ(x)` of Berkovich, through which statements about a point are reduced to statements about a
complete valued field. No completeness of `R` and no nonarchimedean hypothesis is assumed: for the
usual absolute value on `ℤ`, for instance, the completed residue field is the completion `ℝ` of
`ℚ`.

## Main definitions and results

* `MulRingSeminorm.ResidueField`, `MulRingSeminorm.residueMap`: the completed residue field and
  the map into it, with `MulRingSeminorm.norm_residueMap` and
  `MulRingSeminorm.ker_residueMap`. The residue map makes `p.ResidueField` an `R`-algebra, through
  an instance scoped to `MulRingSeminorm`.
* `MulRingSeminorm.isUltrametricDist_residueField`: the residue field of a nonarchimedean
  seminorm is ultrametric.
* `MulRingSeminorm.isUltrametricDist_residueField_of_forall_natCast_le_one`: it is enough that the
  seminorm is at most one on the natural numbers.
* `MulRingSeminorm.denseRange_residueMap_div`: the quotients `p.residueMap a / p.residueMap b`,
  that is the fraction field of `R ⧸ p.ker`, are dense; in `algebraMap` form this is
  `MulRingSeminorm.denseRange_algebraMap_residueField_div`.
* `MulRingSeminorm.norm_residueField_eq_zero_or_eq_one`: if `p` takes only the values `0` and
  `1`, so does the norm of the residue field.
* `MulRingSeminorm.residueFieldLift`: universal property. A ring homomorphism `φ` from `R` to a
  complete normed field with `‖φ a‖ = p a` extends, through `AbsoluteValue.Completion.lift`, to an
  isometric embedding of the residue field (`MulRingSeminorm.norm_residueFieldLift`), uniquely
  among continuous ring homomorphisms (`MulRingSeminorm.eq_residueFieldLift`, from
  `MulRingSeminorm.ringHom_ext`).
* `MulRingSeminorm.residueFieldEquivOfDenseRange`: if moreover the quotients `φ a / φ b` are
  dense, the lift is an isomorphism, so a complete normed field is recognised as the completed
  residue field.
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
completion `(fractionAbs p).Completion`. The proofs below apply the general lemmas about
`AbsoluteValue.Completion` to that completion and transfer them to `p.ResidueField` by unfolding
`MulRingSeminorm.ResidueField` and, through `residueMap_apply`, `MulRingSeminorm.residueMap`; this
happens only in this file, and the public API does not depend on the definition. -/

/-- The canonical ring homomorphism from `R` to its completed residue field at `p`. -/
noncomputable def residueMap : R →+* p.ResidueField :=
  (algebraMap (FractionRing (R ⧸ p.ker)) (fractionAbs p).Completion).comp
    ((algebraMap (R ⧸ p.ker) (FractionRing (R ⧸ p.ker))).comp (Ideal.Quotient.mk p.ker))

/-- `p.residueMap` is the composite `R → R ⧸ p.ker → FractionRing (R ⧸ p.ker) → p.ResidueField`. -/
private theorem residueMap_apply (a : R) :
    p.residueMap a = algebraMap (FractionRing (R ⧸ p.ker)) (fractionAbs p).Completion
      (algebraMap (R ⧸ p.ker) (FractionRing (R ⧸ p.ker)) (Ideal.Quotient.mk p.ker a)) :=
  rfl

/-- The completed residue field is an `R`-algebra through `p.residueMap`. This is a scoped
instance, available after `open scoped MulRingSeminorm`: for `R = ℤ` it is propositionally, not
definitionally, equal to the canonical `ℤ`-algebra structure, so it is not registered globally. -/
noncomputable scoped instance : Algebra R p.ResidueField :=
  p.residueMap.toAlgebra

@[simp]
theorem algebraMap_residueField_apply (a : R) :
    algebraMap R p.ResidueField a = p.residueMap a :=
  (rfl)

/-- The residue map realizes the seminorm: `p` is the norm of the image in the residue field. -/
@[simp]
theorem norm_residueMap (a : R) : ‖p.residueMap a‖ = p a := by
  rw [residueMap_apply]
  exact (AbsoluteValue.Completion.norm_algebraMap _ _).trans <| by
    rw [fractionAbs, TauCeti.fractionRingAbsoluteValue_algebraMap, kerLift_mk]

/-- The kernel of `p.residueMap` is `p.ker`. -/
@[simp]
theorem ker_residueMap : RingHom.ker p.residueMap = p.ker := by
  ext a
  simp [← norm_eq_zero (a := p.residueMap a)]

/-- The quotients `p.residueMap a / p.residueMap b`, which form the image of the fraction field of
`R ⧸ p.ker`, are dense in the completed residue field. -/
theorem denseRange_residueMap_div :
    DenseRange fun c : R × R ↦ p.residueMap c.1 / p.residueMap c.2 := by
  refine Dense.mono ?_ (AbsoluteValue.Completion.denseRange_algebraMap (fractionAbs p))
  rintro _ ⟨z, rfl⟩
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p.ker) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨(a, b), ?_⟩
  simp only [residueMap_apply]
  exact (map_div₀ _ _ _).symm

/-- `MulRingSeminorm.denseRange_residueMap_div` stated with the `algebraMap` of the scoped
`R`-algebra structure on `p.ResidueField`. -/
theorem denseRange_algebraMap_residueField_div :
    DenseRange fun c : R × R ↦
      algebraMap R p.ResidueField c.1 / algebraMap R p.ResidueField c.2 := by
  simpa using p.denseRange_residueMap_div

/-- If `p` takes only the values `0` and `1`, so does the norm of its completed residue field: the
quotients of values of `p` are dense in `p.ResidueField`. -/
theorem norm_residueField_eq_zero_or_eq_one (hp : ∀ a, p a = 0 ∨ p a = 1)
    (z : p.ResidueField) : ‖z‖ = 0 ∨ ‖z‖ = 1 := by
  have hclosed : IsClosed {z : p.ResidueField | ‖z‖ = 0 ∨ ‖z‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).union
      (isClosed_eq continuous_norm continuous_const)
  refine p.denseRange_residueMap_div.induction_on z hclosed fun c ↦ ?_
  simp only [norm_div, norm_residueMap]
  rcases hp c.2 with h | h <;> rcases hp c.1 with h' | h' <;> simp [h, h']

/-- Two continuous ring homomorphisms out of the completed residue field into a Hausdorff
topological semiring agree as soon as they agree on the image of `R`. -/
theorem ringHom_ext {S : Type*} [Semiring S] [TopologicalSpace S] [T2Space S]
    {f g : p.ResidueField →+* S} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f (p.residueMap a) = g (p.residueMap a)) : f = g :=
  RingHom.ext_of_denseRange_div p.denseRange_residueMap_div hf hg h

/-- The completed residue field of a nonarchimedean seminorm is an ultrametric field. -/
theorem isUltrametricDist_residueField (hp : IsNonarchimedean p) :
    IsUltrametricDist p.ResidueField :=
  (TauCeti.isNonarchimedean_fractionRingAbsoluteValue _ _
    (p.isNonarchimedean_kerLift hp)).isUltrametricDist_completion

/-- The completed residue field of a multiplicative seminorm that is at most one on the natural
numbers is an ultrametric field. -/
theorem isUltrametricDist_residueField_of_forall_natCast_le_one (hp : ∀ n : ℕ, p (n : R) ≤ 1) :
    IsUltrametricDist p.ResidueField :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
    simpa only [← map_natCast p.residueMap, norm_residueMap] using hp n

section Lift

variable {L : Type*} [NormedField L] (φ : R →+* L) (hφ : ∀ a, ‖φ a‖ = p a)

include hφ in
private theorem apply_eq_zero_iff_map_eq_zero (a : R) : p a = 0 ↔ φ a = 0 := by
  rw [← hφ, norm_eq_zero]

private theorem norm_kerLiftHom (u : R ⧸ p.ker) :
    ‖p.kerLiftHom φ (p.apply_eq_zero_iff_map_eq_zero φ hφ) u‖ = p.kerLift u := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [kerLiftHom_mk, hφ, kerLift_mk]

/-- The field embedding of the fraction field of `R ⧸ p.ker` into `L` induced by `φ`. -/
private noncomputable def fractionLift : FractionRing (R ⧸ p.ker) →+* L :=
  IsFractionRing.lift (p.kerLiftHom_injective φ (p.apply_eq_zero_iff_map_eq_zero φ hφ))

private theorem norm_fractionLift (z : FractionRing (R ⧸ p.ker)) :
    ‖p.fractionLift φ hφ z‖ = fractionAbs p z := by
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p.ker) z
  simp [fractionLift, fractionAbs, p.norm_kerLiftHom φ hφ]

variable [CompleteSpace L]

/-- **Universal property of the completed residue field.** A ring homomorphism `φ` from `R` to a
complete normed field `L` with `‖φ a‖ = p a` for all `a` extends along `p.residueMap` to a ring
homomorphism `p.ResidueField →+* L` (`MulRingSeminorm.residueFieldLift_residueMap`). The extension
is isometric (`MulRingSeminorm.norm_residueFieldLift`), and it is the only continuous ring
homomorphism extending `φ` (`MulRingSeminorm.eq_residueFieldLift`). -/
noncomputable def residueFieldLift : p.ResidueField →+* L :=
  AbsoluteValue.Completion.lift (p.fractionLift φ hφ) (p.norm_fractionLift φ hφ)

@[simp]
theorem residueFieldLift_residueMap (a : R) :
    p.residueFieldLift φ hφ (p.residueMap a) = φ a := by
  rw [residueMap_apply]
  exact (AbsoluteValue.Completion.lift_algebraMap _ _ _).trans <| by
    simp [fractionLift]

theorem isometry_residueFieldLift : Isometry (p.residueFieldLift φ hφ) :=
  AbsoluteValue.Completion.isometry_lift _ _

@[simp]
theorem norm_residueFieldLift (z : p.ResidueField) : ‖p.residueFieldLift φ hφ z‖ = ‖z‖ :=
  AbsoluteValue.Completion.norm_lift _ _ z

/-- A continuous ring homomorphism extending `φ` is `p.residueFieldLift φ hφ`. -/
theorem eq_residueFieldLift {g : p.ResidueField →+* L} (hg : Continuous g)
    (h : ∀ a, g (p.residueMap a) = φ a) : g = p.residueFieldLift φ hφ :=
  p.ringHom_ext hg (p.isometry_residueFieldLift φ hφ).continuous fun a ↦ by simp [h]

variable {φ} (hd : DenseRange fun c : R × R ↦ φ c.1 / φ c.2)

include hd in
/-- If the quotients `φ a / φ b` are dense in `L`, then `p.residueFieldLift φ hφ` is bijective. -/
theorem bijective_residueFieldLift : Function.Bijective (p.residueFieldLift φ hφ) := by
  have hiso := p.isometry_residueFieldLift φ hφ
  refine ⟨hiso.injective, Set.range_eq_univ.mp ?_⟩
  have hdense : DenseRange (p.residueFieldLift φ hφ) := hd.mono <| by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨p.residueMap a / p.residueMap b, by simp⟩
  rw [← hdense.closure_range, hiso.isUniformInducing.isComplete_range.isClosed.closure_eq]

/-- **Recognising a completed residue field.** If `φ : R →+* L` takes values in a complete normed
field `L`, realizes `p` (`‖φ a‖ = p a`) and has dense quotients `φ a / φ b`, then `L` is the
completed residue field of `p`, through `p.residueFieldLift φ hφ`. This identifies, for instance,
`ℝ` and `ℚ_[p]` with the completed residue fields of the usual and `p`-adic absolute values on
`ℤ`. -/
noncomputable def residueFieldEquivOfDenseRange : p.ResidueField ≃+* L :=
  RingEquiv.ofBijective (p.residueFieldLift φ hφ) (p.bijective_residueFieldLift hφ hd)

@[simp]
theorem residueFieldEquivOfDenseRange_apply (z : p.ResidueField) :
    p.residueFieldEquivOfDenseRange hφ hd z = p.residueFieldLift φ hφ z :=
  RingEquiv.ofBijective_apply _ _ z

@[simp]
theorem residueFieldEquivOfDenseRange_symm_apply (a : R) :
    (p.residueFieldEquivOfDenseRange hφ hd).symm (φ a) = p.residueMap a :=
  (RingEquiv.symm_apply_eq _).mpr (p.residueFieldLift_residueMap φ hφ a).symm

@[simp]
theorem norm_residueFieldEquivOfDenseRange_symm (x : L) :
    ‖(p.residueFieldEquivOfDenseRange hφ hd).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (p.residueFieldEquivOfDenseRange hφ hd).apply_symm_apply x]
  exact (p.norm_residueFieldLift φ hφ _).symm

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

/-- The residue-field map of the identity is the identity. -/
@[simp]
theorem residueFieldMap_id :
    residueFieldMap (RingHom.id R) (fun _ ↦ rfl) = RingHom.id p.ResidueField :=
  (p.eq_residueFieldLift _ _ continuous_id fun _ ↦ rfl).symm

/-- Residue-field maps compose: the map induced by `g.comp f` is the composite of the maps induced
by `f` and `g`. -/
theorem residueFieldMap_comp (g : S →+* T) (f : R →+* S) (hg : ∀ b, r (g b) = q b)
    (hf : ∀ a, q (f a) = p a) :
    residueFieldMap (g.comp f) (fun a ↦ (hg (f a)).trans (hf a)) =
      (residueFieldMap g hg).comp (residueFieldMap f hf) :=
  (p.eq_residueFieldLift _ _ ((isometry_residueFieldMap g hg).continuous.comp
    (isometry_residueFieldMap f hf).continuous) fun a ↦ by simp).symm

end Map

end MulRingSeminorm
