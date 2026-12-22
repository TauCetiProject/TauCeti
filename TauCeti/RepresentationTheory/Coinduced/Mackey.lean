/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import Mathlib.Tactic.Group

/-!
# Coinduced functions on a double coset

Let `H` and `Q` be subgroups of a group `G` and `σ` a representation of `H`. For `s : G`, the
conjugation `y ↦ s⁻¹ y s` maps the Mackey subgroup `Q ∩ s H s⁻¹` to `H` (`TauCeti.mackeyToH`), and
the pullback of `σ` along it is the *orbit representation* `Representation.mackeyRep σ Q s`. For
`x = s⁻¹` this is the representation `x⁻¹ · σ` of `Q ∩ x⁻¹ H x`, on which `y` acts by `σ(x y x⁻¹)`.
If `f` is a function on `G` with `f (h g) = σ(h) f(g)`, then `q ↦ f (s⁻¹ q)` is a function on `Q`
with the same property for the orbit representation. In the other direction, a covariant function
`φ` on `Q` extends by zero to a covariant function on `G`, supported on `H s⁻¹ Q`, whose value at
`h s⁻¹ q` is `σ(h) φ(q)`.

## Main definitions

* `Representation.mackeyRep σ Q s`: the orbit representation.
* `Representation.coindMackeyRes`: restriction of coinduced functions to a double coset.
* `Representation.coindMackeyExtend`: extension by zero from a double coset.

## Main results

* `Representation.coindMackeyRes_coindMackeyExtend`: restriction undoes extension by zero.
* `Representation.coindSupport_coindMackeyRes`, `Representation.coindSupport_coindMackeyExtend`: the
  supports modulo the inducing subgroup correspond under the orbit map `TauCeti.mackeyCoset`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460.
-/

public section

noncomputable section

open Function Set

open TauCeti

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G}

/-- **The orbit representation**: the representation of the Mackey subgroup `Q ∩ s H s⁻¹` on which
`y` acts by `σ(s⁻¹ y s)`. -/
abbrev mackeyRep (σ : Representation A H V) (Q : Subgroup G) (s : G) :
    Representation A ((mackeySubgroup s H Q).subgroupOf Q) V :=
  σ.comp (mackeyToH s H Q)

variable (σ : Representation A H V) (Q : Subgroup G) (s : G)

/-- **Restriction to a double coset**: the map sending a function `f` on `G` with
`f (h g) = σ(h) f(g)` to the function `q ↦ f (s⁻¹ q)` on `Q`. -/
def coindMackeyRes : IntertwiningMap ((σ.coind H.subtype).comp Q.subtype)
    ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype) where
  toFun f := ⟨fun q ↦ f.val (s⁻¹ * q), mem_coindV.2 fun y q ↦ by
    rw [MonoidHom.comp_apply, ← f.property]
    simp [mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' q := LinearMap.ext fun f ↦ Subtype.ext <| funext fun q' ↦
    congrArg f.val (by simp [mul_assoc])

variable {σ Q s}

@[simp]
theorem coindMackeyRes_apply (f : σ.coindV H.subtype) (q : Q) :
    (σ.coindMackeyRes Q s f).val q = f.val (s⁻¹ * q) :=
  (rfl)

/-- The support of the restriction of `f` to a double coset is the part of the support of `f` in the
corresponding orbit. -/
theorem coindSupport_coindMackeyRes (f : σ.coindV H.subtype) :
    coindSupport (σ.coindMackeyRes Q s f) = mackeyCoset s H Q ⁻¹' coindSupport f := by
  ext u
  induction u using QuotientGroup.induction_on with | H u =>
  obtain ⟨q, rfl⟩ := inv_surjective u
  have h : mackeyCoset s H Q ((q⁻¹ : Q) : Q ⧸ _) = (((s⁻¹ * q)⁻¹ : G) : G ⧸ H) := by simp
  rw [mem_preimage, h, coindSupport_mk_inv_mem_iff, coindSupport_mk_inv_mem_iff,
    coindMackeyRes_apply]

/-- Two expressions `h s⁻¹ q = h' s⁻¹ q'` give the same value `σ(h) φ(q) = σ(h') φ(q')`, for `φ`
covariant under the orbit representation. -/
private theorem apply_eq_of_mul_inv_mul_eq
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {h h' : H}
    {q q' : Q} (e : (h : G) * s⁻¹ * q = h' * s⁻¹ * q') : σ h (φ.val q) = σ h' (φ.val q') := by
  -- `y = q q'⁻¹` lies in the Mackey subgroup, and `s⁻¹ y s = h⁻¹ h'`.
  have hy : s⁻¹ * ((q * q'⁻¹ : Q) : G) * s = (h⁻¹ * h' : H) := by
    have : (q : G) = s * (h : G)⁻¹ * (h' * s⁻¹ * q') := by rw [← e]; group
    push_cast
    rw [this]
    group
  let y : (mackeySubgroup s H Q).subgroupOf Q := ⟨q * q'⁻¹, Subgroup.mem_subgroupOf.2
    (mem_mackeySubgroup_iff.2 ⟨SetLike.coe_mem _, hy ▸ SetLike.coe_mem _⟩)⟩
  have hq : q = (y : Q) * q' := (inv_mul_cancel_right q q').symm
  have hyh : mackeyToH s H Q y = h⁻¹ * h' := Subtype.ext ((coe_mackeyToH_apply s H Q y).trans hy)
  have hφ : φ.val q = σ (h⁻¹ * h') (φ.val q') := by
    rw [← hyh]
    exact (congrArg φ.val hq).trans (φ.property y q')
  rw [hφ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

open scoped Classical in
/-- The extension by zero of a covariant function on `Q` to `G`, as a function. -/
private def mackeyExtendFun
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (g : G) : V :=
  if e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g then σ e.choose.1 (φ.val e.choose.2) else 0

private theorem mackeyExtendFun_mul
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (h : H) (q : Q) :
    mackeyExtendFun φ (h * s⁻¹ * q) = σ h (φ.val q) := by
  have e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = h * s⁻¹ * q := ⟨(h, q), rfl⟩
  rw [mackeyExtendFun, dite_eq_left e]
  exact apply_eq_of_mul_inv_mul_eq φ e.choose_spec

private theorem mackeyExtendFun_eq_zero
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {g : G}
    (hg : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g) : mackeyExtendFun φ g = 0 :=
  dite_eq_right hg

omit [AddCommMonoid V] in
/-- Two functions on `G` with values in `V` agree if they agree on `H s⁻¹ Q` and both vanish off
it. -/
private theorem funext_doubleCoset {f f' : G → V} (h : ∀ (h : H) (q : Q),
      f (h * s⁻¹ * q) = f' (h * s⁻¹ * q))
    (h₀ : ∀ g, (¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g) → f g = f' g) : f = f' :=
  funext fun g ↦ by
    by_cases e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g
    · obtain ⟨p, rfl⟩ := e
      exact h p.1 p.2
    · exact h₀ g e

variable (σ Q s)

/-- **Extension by zero from a double coset**: the map sending a covariant function `φ` on `Q` to
the function on `G` that vanishes off `H s⁻¹ Q` and whose value at `h s⁻¹ q` is `σ(h) φ(q)`. -/
def coindMackeyExtend :
    ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype).IntertwiningMap
      ((σ.coind H.subtype).comp Q.subtype) where
  toFun φ := ⟨mackeyExtendFun φ, mem_coindV.2 fun h g ↦ by
    rw [Subgroup.subtype_apply]
    by_cases e : ∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g
    · obtain ⟨p, rfl⟩ := e
      rw [mackeyExtendFun_mul, ← mul_apply_eq_comp, ← map_mul, ← mackeyExtendFun_mul]
      simp [mul_assoc]
    · have e' : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = h * g := fun ⟨p, hp⟩ ↦
        e ⟨(h⁻¹ * p.1, p.2), by rw [← inv_mul_eq_iff_eq_mul.2 hp]; simp [mul_assoc]⟩
      rw [mackeyExtendFun_eq_zero φ e, mackeyExtendFun_eq_zero φ e', map_zero]⟩
  map_add' φ ψ := Subtype.ext <| funext_doubleCoset (H := H) (Q := Q) (s := s)
    (fun h q ↦ by simp [mackeyExtendFun_mul]) fun g e ↦ by simp [mackeyExtendFun_eq_zero _ e]
  map_smul' c φ := Subtype.ext <| funext_doubleCoset (H := H) (Q := Q) (s := s)
    (fun h q ↦ by simp [mackeyExtendFun_mul]) fun g e ↦ by simp [mackeyExtendFun_eq_zero _ e]
  isIntertwining' q := LinearMap.ext fun φ ↦ Subtype.ext <|
    funext_doubleCoset (H := H) (Q := Q) (s := s)
      (fun h q' ↦ by
        have e : (h : G) * s⁻¹ * q' * q = h * s⁻¹ * (q' * q : Q) := by simp [mul_assoc]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
          Subgroup.subtype_apply, coe_coind_apply, e, mackeyExtendFun_mul])
      fun g e ↦ by
        have e' : ¬∃ p : H × Q, (p.1 : G) * s⁻¹ * p.2 = g * q := fun ⟨p, hp⟩ ↦
          e ⟨(p.1, p.2 * q⁻¹), by
            rw [Subgroup.coe_mul, ← mul_assoc, hp, Subgroup.coe_inv, mul_inv_cancel_right]⟩
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
          Subgroup.subtype_apply, coe_coind_apply, mackeyExtendFun_eq_zero _ e,
          mackeyExtendFun_eq_zero _ e']

variable {σ Q s}

/-- The extension by zero of `φ` takes the value `σ(h) φ(q)` at `h s⁻¹ q`. -/
@[simp]
theorem coindMackeyExtend_apply_mul
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (h : H) (q : Q) :
    (σ.coindMackeyExtend Q s φ).val (h * s⁻¹ * q) = σ h (φ.val q) :=
  mackeyExtendFun_mul φ h q

/-- The extension by zero vanishes off the double coset `H s⁻¹ Q`. -/
theorem coindMackeyExtend_apply_eq_zero
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {g : G}
    (hg : ((g⁻¹ : G) : G ⧸ H) ∉ range (mackeyCoset s H Q)) :
    (σ.coindMackeyExtend Q s φ).val g = 0 :=
  mackeyExtendFun_eq_zero φ fun ⟨p, hp⟩ ↦ hg ⟨((p.2⁻¹ : Q) : Q ⧸ _), by
    rw [mackeyCoset_mk, QuotientGroup.eq, ← hp]
    simp [mul_assoc]⟩

/-- Restriction to a double coset undoes extension by zero from it. -/
@[simp]
theorem coindMackeyRes_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    σ.coindMackeyRes Q s (σ.coindMackeyExtend Q s φ) = φ :=
  Subtype.ext <| funext fun q ↦ by
    simpa using coindMackeyExtend_apply_mul φ 1 q

/-- The support of the extension by zero of `φ` is the image of the support of `φ` in the orbit. -/
theorem coindSupport_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    coindSupport (σ.coindMackeyExtend Q s φ) = mackeyCoset s H Q '' coindSupport φ := by
  conv_rhs => rw [← coindMackeyRes_coindMackeyExtend φ, coindSupport_coindMackeyRes,
    image_preimage_eq_inter_range]
  refine (inter_eq_left.2 fun t ht ↦ ?_).symm
  by_contra h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨g, rfl⟩ := inv_surjective a
  exact coindSupport_mk_inv_mem_iff.1 ht (coindMackeyExtend_apply_eq_zero φ h)

end Representation
