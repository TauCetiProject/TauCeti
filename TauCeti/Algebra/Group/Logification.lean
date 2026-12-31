/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.Congruence.Hom

/-!
# The logification of a homomorphism of commutative monoids

Let `α : M →* R` be a homomorphism of commutative monoids; in logarithmic geometry `R` is the
multiplicative monoid of a ring and `α` is a *prelog structure*. It is a *log structure* when it
restricts to an isomorphism `α⁻¹(Rˣ) ≅ Rˣ`, that is, when both `α⁻¹(Rˣ) = Mˣ` and `α` identifies
`Mˣ` with `Rˣ`; neither condition implies the other. Its **logification**,
or associated log structure (Kato, §1.3), is the pushout of commutative monoids

```text
Mᵃ = M ⊔_{α⁻¹(Rˣ)} Rˣ
```

of the inclusion of the submonoid `α⁻¹(Rˣ)` into `M` and of `α : α⁻¹(Rˣ) →* Rˣ`, together with the
homomorphism `αᵃ : Mᵃ →* R` induced by `α` and the inclusion of `Rˣ`. We construct it as the
quotient of `M × Rˣ` by the congruence

```text
(m, u) ~ (m', u')  ↔  ∃ s t ∈ α⁻¹(Rˣ), s * m = t * m' ∧ α t * u = α s * u',
```

which identifies `(s * m, u)` with `(m, α s * u)` for `s ∈ α⁻¹(Rˣ)`. Every element of `Mᵃ` is a
product `m * u` of the images of `m ∈ M` and `u ∈ Rˣ`.

* `αᵃ` is a log structure: an element of `Mᵃ` is a unit as soon as its image under `αᵃ` is, and
  `αᵃ` identifies the units of `Mᵃ` with `Rˣ`; the units of `Mᵃ` are exactly the image of `Rˣ`.
* `M → Mᵃ` and `Rˣ → Mᵃ` form a pushout square: monoid homomorphisms out of `Mᵃ` correspond to
  pairs of homomorphisms out of `M` and `Rˣ` that agree on `α⁻¹(Rˣ)`.
* If `α` is already a log structure, `M → Mᵃ` is an isomorphism.

## Main definitions

* `MonoidHom.Logification α`: the commutative monoid `M ⊔_{α⁻¹(Rˣ)} Rˣ`.
* `MonoidHom.toLogification α : M →* α.Logification` and
  `MonoidHom.unitsToLogification α : Rˣ →* α.Logification`: the two structure maps.
* `MonoidHom.logificationHom α : α.Logification →* R`: the associated log structure `αᵃ`.
* `MonoidHom.logificationLift`: the universal property of the pushout.

## Main statements

* `MonoidHom.Logification.induction_on`: every element is `m * u` for `m ∈ M` and `u ∈ Rˣ`.
* `MonoidHom.toLogification_mul_unitsToLogification_eq_iff`: when two such products are equal.
* `MonoidHom.Logification.hom_ext`: homomorphisms out of the logification are determined on `M`
  and `Rˣ`.
* `MonoidHom.isLocalHom_logificationHom` and `MonoidHom.unitsMap_logificationHom_bijective`: the
  logification is a log structure.
* `MonoidHom.toLogification_bijective`: logifying a log structure changes nothing.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, in: Algebraic analysis, geometry, and
  number theory (Baltimore, 1988), Johns Hopkins Univ. Press, 1989, §1.3.
* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Proposition 2.14.
-/

public section

namespace MonoidHom

variable {M R X : Type*} [CommMonoid M] [CommMonoid R] [CommMonoid X] (α : M →* R)

/-- The congruence on `M × Rˣ` whose quotient is the logification `M ⊔_{α⁻¹(Rˣ)} Rˣ` of
`α : M →* R`: `(m, u)` and `(m', u')` are related when `s * m = t * m'` and `α t * u = α s * u'`
for some `s` and `t` with `α s` and `α t` units. -/
def logificationCon : Con (M × Rˣ) where
  r x y := ∃ s t : M, IsUnit (α s) ∧ IsUnit (α t) ∧ s * x.1 = t * y.1 ∧
    α t * (x.2 : R) = α s * (y.2 : R)
  iseqv :=
    { refl _ := ⟨1, 1, by simp⟩
      symm := fun ⟨s, t, hs, ht, h₁, h₂⟩ => ⟨t, s, ht, hs, h₁.symm, h₂.symm⟩
      trans {x y z} := fun ⟨s, t, hs, ht, h₁, h₂⟩ ⟨s', t', hs', ht', h₁', h₂'⟩ =>
        ⟨s' * s, t * t', by simpa using hs'.mul hs, by simpa using ht.mul ht',
          by rw [mul_assoc, h₁, mul_left_comm, h₁', mul_assoc],
          by
            calc α (t * t') * x.2 = α t' * (α t * x.2) := by
                  rw [map_mul]; simp only [mul_comm, mul_left_comm]
              _ = α s * (α t' * y.2) := by rw [h₂]; simp only [mul_comm, mul_left_comm]
              _ = α (s' * s) * z.2 := by
                  rw [h₂', map_mul]; simp only [mul_comm, mul_left_comm]⟩ }
  mul' := fun ⟨s, t, hs, ht, h₁, h₂⟩ ⟨s', t', hs', ht', h₁', h₂'⟩ =>
    ⟨s * s', t * t', by simpa using hs.mul hs', by simpa using ht.mul ht',
      by
        simp only [Prod.fst_mul]
        rw [mul_mul_mul_comm, h₁, h₁', mul_mul_mul_comm],
      by
        simp only [Prod.snd_mul, Units.val_mul, map_mul]
        rw [mul_mul_mul_comm, h₂, h₂', mul_mul_mul_comm]⟩

/-- Unfolds the congruence `MonoidHom.logificationCon α`: `x` and `y` are related when
`s * x.1 = t * y.1` and `α t * x.2 = α s * y.2` for some `s` and `t` with `α s` and `α t` units. -/
theorem logificationCon_iff {x y : M × Rˣ} :
    logificationCon α x y ↔ ∃ s t : M, IsUnit (α s) ∧ IsUnit (α t) ∧ s * x.1 = t * y.1 ∧
      α t * (x.2 : R) = α s * (y.2 : R) :=
  Iff.rfl

/-- The **logification** `M ⊔_{α⁻¹(Rˣ)} Rˣ` of a homomorphism of commutative monoids `α : M →* R`
(Kato, §1.3): the pushout of the inclusion `α⁻¹(Rˣ) → M` and of `α : α⁻¹(Rˣ) →* Rˣ`. With
`MonoidHom.logificationHom α` it is the log structure associated with the prelog structure `α`. -/
def Logification : Type _ :=
  (logificationCon α).Quotient

instance : CommMonoid α.Logification :=
  inferInstanceAs (CommMonoid (logificationCon α).Quotient)

/-- The quotient map `M × Rˣ →* M ⊔_{α⁻¹(Rˣ)} Rˣ`. -/
private def logificationMk : M × Rˣ →* α.Logification :=
  (logificationCon α).mk'

private theorem mk_surjective : Function.Surjective (logificationMk α) :=
  Con.mk'_surjective

private theorem mk_eq_mk_iff {x y : M × Rˣ} :
    logificationMk α x = logificationMk α y ↔ logificationCon α x y :=
  Con.eq _

/-- The structure map `M →* M ⊔_{α⁻¹(Rˣ)} Rˣ`. -/
def toLogification : M →* α.Logification :=
  (logificationMk α).comp (MonoidHom.inl M Rˣ)

/-- The structure map `Rˣ →* M ⊔_{α⁻¹(Rˣ)} Rˣ`. -/
def unitsToLogification : Rˣ →* α.Logification :=
  (logificationMk α).comp (MonoidHom.inr M Rˣ)

/-- The class of `(m, u)` is the product of the images of `m` and `u`. -/
private theorem mk_eq (x : M × Rˣ) :
    logificationMk α x = α.toLogification x.1 * α.unitsToLogification x.2 := by
  rw [toLogification, unitsToLogification, comp_apply, comp_apply, ← map_mul, inl_apply,
    inr_apply, Prod.mk_mul_mk, mul_one, one_mul]

namespace Logification

variable {α}

/-- Every element of the logification is the product of the images of some `m ∈ M` and
`u ∈ Rˣ`. -/
@[elab_as_elim]
protected theorem induction_on {C : α.Logification → Prop} (x : α.Logification)
    (h : ∀ (m : M) (u : Rˣ), C (α.toLogification m * α.unitsToLogification u)) : C x := by
  obtain ⟨y, rfl⟩ := mk_surjective α x
  rw [mk_eq]
  exact h y.1 y.2

/-- Two homomorphisms out of the logification agree as soon as they agree on the images of `M`
and of `Rˣ`. -/
@[ext]
theorem hom_ext {Y : Type*} [MulOneClass Y] {f g : α.Logification →* Y}
    (h₁ : f.comp α.toLogification = g.comp α.toLogification)
    (h₂ : f.comp α.unitsToLogification = g.comp α.unitsToLogification) : f = g := by
  ext x
  induction x using Logification.induction_on with
  | h m u =>
    rw [map_mul, map_mul]
    exact congr_arg₂ (· * ·) (DFunLike.congr_fun h₁ m) (DFunLike.congr_fun h₂ u)

end Logification

/-- Two products of an element of `M` and a unit of `R` agree in the logification exactly when
`s * m = t * m'` and `α t * u = α s * u'` for some `s` and `t` with `α s` and `α t` units. -/
theorem toLogification_mul_unitsToLogification_eq_iff {m m' : M} {u u' : Rˣ} :
    α.toLogification m * α.unitsToLogification u =
        α.toLogification m' * α.unitsToLogification u' ↔
      ∃ s t : M, IsUnit (α s) ∧ IsUnit (α t) ∧ s * m = t * m' ∧ α t * (u : R) = α s * (u' : R) := by
  rw [← mk_eq α (m, u), ← mk_eq α (m', u'), mk_eq_mk_iff, logificationCon_iff]

/-- An element of `M` whose image under `α` is the unit `u` has the same image in the
logification as `u`. -/
theorem toLogification_eq_unitsToLogification {m : M} {u : Rˣ} (h : α m = u) :
    α.toLogification m = α.unitsToLogification u := by
  simpa using (α.toLogification_mul_unitsToLogification_eq_iff (m := m) (m' := 1) (u := 1)
    (u' := u)).2 ⟨1, m, by simp, h ▸ u.isUnit, by simp, by simp [h]⟩

/-- The unit group `Rˣ` embeds into the logification. -/
theorem unitsToLogification_injective : Function.Injective α.unitsToLogification := by
  intro u u' h
  obtain ⟨s, t, hs, -, h₁, h₂⟩ := (α.toLogification_mul_unitsToLogification_eq_iff (m := 1)
    (m' := 1)).1 (by simpa using h)
  rw [mul_one, mul_one] at h₁
  rw [← h₁] at h₂
  exact Units.ext (hs.mul_left_cancel h₂)

/-! ### The universal property of the pushout -/

/-- The universal property of the logification as a pushout: a homomorphism `f` out of `M` and a
homomorphism `g` out of `Rˣ` that agree on `α⁻¹(Rˣ)` (`f m = g u` whenever `α m = u`) induce a
homomorphism out of `M ⊔_{α⁻¹(Rˣ)} Rˣ`. -/
def logificationLift (f : M →* X) (g : Rˣ →* X) (hfg : ∀ (m : M) (u : Rˣ), α m = u → f m = g u) :
    α.Logification →* X :=
  (logificationCon α).lift (f.coprod g) fun x y h => by
    obtain ⟨s, t, hs, ht, h₁, h₂⟩ := (logificationCon_iff α).1 h
    rw [Con.ker_rel, coprod_apply, coprod_apply]
    have hfs := hfg s hs.unit hs.unit_spec.symm
    have hft := hfg t ht.unit ht.unit_spec.symm
    have hu : ht.unit * x.2 = hs.unit * y.2 := Units.ext (by simpa using h₂)
    refine ((Group.isUnit (hs.unit * ht.unit)).map g).mul_left_cancel ?_
    calc g (hs.unit * ht.unit) * (f x.1 * g x.2) = f (s * x.1) * g (ht.unit * x.2) := by
          rw [map_mul, map_mul, map_mul, hfs]; simp only [mul_comm, mul_left_comm]
      _ = f (t * y.1) * g (hs.unit * y.2) := by rw [h₁, hu]
      _ = g (hs.unit * ht.unit) * (f y.1 * g y.2) := by
          rw [map_mul, map_mul, map_mul, hft]; simp only [mul_comm, mul_left_comm]

section Lift

variable {α}
variable (f : M →* X) (g : Rˣ →* X) (hfg : ∀ (m : M) (u : Rˣ), α m = u → f m = g u)

private theorem logificationLift_mk (x : M × Rˣ) :
    α.logificationLift f g hfg (logificationMk α x) = f x.1 * g x.2 :=
  Con.lift_mk' ..

@[simp]
theorem logificationLift_toLogification (m : M) :
    α.logificationLift f g hfg (α.toLogification m) = f m := by
  rw [toLogification, comp_apply, logificationLift_mk, inl_apply, map_one, mul_one]

@[simp]
theorem logificationLift_unitsToLogification (u : Rˣ) :
    α.logificationLift f g hfg (α.unitsToLogification u) = g u := by
  rw [unitsToLogification, comp_apply, logificationLift_mk, inr_apply, map_one, one_mul]

@[simp]
theorem logificationLift_comp_toLogification :
    (α.logificationLift f g hfg).comp α.toLogification = f := by
  ext
  simp

@[simp]
theorem logificationLift_comp_unitsToLogification :
    (α.logificationLift f g hfg).comp α.unitsToLogification = g := by
  ext
  simp

/-- Uniqueness in the universal property of the logification. -/
theorem eq_logificationLift {F : α.Logification →* X} (h₁ : F.comp α.toLogification = f)
    (h₂ : F.comp α.unitsToLogification = g) : F = α.logificationLift f g hfg :=
  Logification.hom_ext (by simp [h₁]) (by simp [h₂])

end Lift

/-! ### The associated log structure -/

/-- The **associated log structure** `αᵃ : M ⊔_{α⁻¹(Rˣ)} Rˣ →* R` of `α`, induced by `α` and the
inclusion of `Rˣ`. It is a log structure (`MonoidHom.isLocalHom_logificationHom`,
`MonoidHom.unitsMap_logificationHom_bijective`) through which `α` factors
(`MonoidHom.logificationHom_comp_toLogification`). -/
def logificationHom : α.Logification →* R :=
  α.logificationLift α (Units.coeHom R) fun _ _ h => h

@[simp]
theorem logificationHom_toLogification (m : M) : α.logificationHom (α.toLogification m) = α m :=
  logificationLift_toLogification ..

@[simp]
theorem logificationHom_unitsToLogification (u : Rˣ) :
    α.logificationHom (α.unitsToLogification u) = u :=
  logificationLift_unitsToLogification ..

/-- The prelog structure `α` factors through its associated log structure. -/
@[simp]
theorem logificationHom_comp_toLogification : α.logificationHom.comp α.toLogification = α := by
  ext m
  simp

variable {α} in
/-- An element of the logification whose image under `αᵃ` is a unit `u` is the image of `u`. -/
theorem eq_unitsToLogification_of_logificationHom_eq {x : α.Logification} {u : Rˣ}
    (h : α.logificationHom x = u) : x = α.unitsToLogification u := by
  induction x using Logification.induction_on with
  | h m v =>
    rw [map_mul, logificationHom_toLogification, logificationHom_unitsToLogification] at h
    have hm : IsUnit (α m) := isUnit_of_mul_isUnit_left (h ▸ u.isUnit)
    rw [α.toLogification_eq_unitsToLogification (IsUnit.unit_spec hm).symm, ← map_mul]
    congr 1
    exact Units.ext (by simpa using h)

/-- The associated log structure is a log structure, first half: an element of the logification
is a unit as soon as its image under `αᵃ` is. -/
instance isLocalHom_logificationHom : IsLocalHom α.logificationHom where
  map_nonunit x h := by
    rw [eq_unitsToLogification_of_logificationHom_eq (IsUnit.unit_spec h).symm]
    exact (Group.isUnit h.unit).map _

/-- The associated log structure is a log structure, second half: `αᵃ` identifies the units of
the logification with those of `R`. -/
theorem unitsMap_logificationHom_bijective : Function.Bijective (Units.map α.logificationHom) := by
  refine ⟨fun x y h => Units.ext ?_,
    fun u => ⟨((Group.isUnit u).map α.unitsToLogification).unit, ?_⟩⟩
  · rw [eq_unitsToLogification_of_logificationHom_eq (u := Units.map α.logificationHom x) rfl,
      eq_unitsToLogification_of_logificationHom_eq (u := Units.map α.logificationHom y) rfl, h]
  · ext
    simp

/-! ### Logifying a log structure -/

variable {α} in
/-- If `α` is a log structure, that is `α⁻¹(Rˣ) = Mˣ` and `α` identifies `Mˣ` with `Rˣ`, then the
map from `M` to its logification is bijective: logifying a log structure changes nothing. -/
theorem toLogification_bijective (h₁ : ∀ m, IsUnit (α m) → IsUnit m)
    (h₂ : Function.Bijective (Units.map α)) : Function.Bijective α.toLogification := by
  refine ⟨fun m m' h => ?_, fun x => ?_⟩
  · obtain ⟨s, t, hs, ht, hm, hst⟩ := (α.toLogification_mul_unitsToLogification_eq_iff
      (u := 1) (u' := 1)).1 (by simpa using h)
    have hst' : (h₁ s hs).unit = (h₁ t ht).unit :=
      h₂.1 (Units.ext (by simpa using hst.symm))
    rw [← (h₁ t ht).unit_spec, ← hst', (h₁ s hs).unit_spec] at hm
    exact (h₁ s hs).mul_left_cancel hm
  · induction x using Logification.induction_on with
    | h m u =>
      obtain ⟨v, hv⟩ := h₂.2 u
      refine ⟨m * v, ?_⟩
      rw [map_mul, α.toLogification_eq_unitsToLogification (m := v) (u := u) (by simp [← hv])]

end MonoidHom
