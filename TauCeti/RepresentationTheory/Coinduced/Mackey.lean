/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.EquivariantExtension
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
`h s⁻¹ q` is `σ(h) φ(q)`; this is the equivariant extension `Representation.cosetExtension` along
`q ↦ s⁻¹ q`.

## Main definitions

* `Representation.mackeyRep σ Q s`: the orbit representation.
* `Representation.coindMackeyRes`: restriction of coinduced functions to a double coset.
* `Representation.coindMackeyExtend`: extension by zero from a double coset.

## Main results

* `Representation.coe_coindMackeyExtend`: the extension by zero is `Representation.cosetExtension`
  along `q ↦ s⁻¹ q`, for data that are compatible by
  `Representation.cosetCompatible_coindV_mackeyRep`.
* `Representation.coindMackeyRes_coindMackeyExtend`,
  `Representation.coindMackeyRes_coindMackeyExtend_of_ne`: restriction undoes extension by zero from
  the same double coset, and kills extension by zero from a different one.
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
    rw [MonoidHom.comp_apply, ← mem_coindV.1 f.property]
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

/-- A function on `Q` covariant under the orbit representation satisfies the compatibility
condition for extension along `(h, q) ↦ h s⁻¹ q`: if `h s⁻¹ q' = s⁻¹ q`, then
`σ(h) φ(q') = φ(q)`. -/
theorem cosetCompatible_coindV_mackeyRep
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    σ.CosetCompatible H.subtype (fun q : Q ↦ s⁻¹ * (q : G)) ⊥ φ.val := by
  refine (σ.cosetCompatible_iff _ _ _ _).2 fun h q q' e ↦ ?_
  rw [Subgroup.mem_bot, mul_assoc, inv_mul_eq_one, Subgroup.subtype_apply] at e
  -- `y = q q'⁻¹` lies in the Mackey subgroup, and `s⁻¹ y s = h`.
  have hy : s⁻¹ * ((q * q'⁻¹ : Q) : G) * s = h := by
    rw [Subgroup.coe_mul, ← mul_assoc, e]
    push_cast
    group
  let y : (mackeySubgroup s H Q).subgroupOf Q := ⟨q * q'⁻¹, Subgroup.mem_subgroupOf.2
    (mem_mackeySubgroup_iff.2 ⟨SetLike.coe_mem _, hy ▸ h.property⟩)⟩
  have hyh : mackeyToH s H Q y = h := Subtype.ext ((coe_mackeyToH_apply s H Q y).trans hy)
  calc σ h (φ.val q')
    _ = σ.mackeyRep Q s y (φ.val q') := by rw [MonoidHom.comp_apply, hyh]
    _ = φ.val (q * q'⁻¹ * q') := (mem_coindV.1 φ.property y q').symm
    _ = φ.val q := by rw [inv_mul_cancel_right]

/-- Extension along `(h, q) ↦ h s⁻¹ q` commutes with right translation by `Q`. -/
private theorem cosetExtension_coind_apply
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (q : Q) :
    σ.cosetExtension H.subtype (fun q : Q ↦ s⁻¹ * (q : G)) ⊥
        ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype q φ).val =
      fun g ↦ σ.cosetExtension H.subtype (fun q : Q ↦ s⁻¹ * (q : G)) ⊥ φ.val (g * q) := by
  -- The right side has the characteristic properties of the extension on the left.
  have hφ := cosetCompatible_coindV_mackeyRep φ
  refine (σ.eq_cosetExtension H.subtype _ ⊥ _ (fun q' ↦ ?_) (fun g k hk ↦ ?_) (fun h g ↦ ?_)
    fun g hg ↦ ?_).symm
  · simpa [mul_assoc] using σ.cosetExtension_apply_map H.subtype _ ⊥ φ.val hφ (q' * q)
  · rw [Subgroup.mem_bot.1 hk, mul_one]
  · rw [mul_assoc, σ.cosetExtension_mul_left H.subtype _ ⊥ φ.val hφ]
  · refine σ.cosetExtension_eq_zero_of_not_exists H.subtype _ ⊥ φ.val fun ⟨h, q', e⟩ ↦
      hg ⟨h, q' * q⁻¹, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at e ⊢
    rw [Subgroup.coe_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ s⁻¹, e, Subgroup.coe_inv,
      mul_inv_cancel_right]

variable (σ Q s)

/-- **Extension by zero from a double coset**: the map sending a covariant function `φ` on `Q` to
the function on `G` that vanishes off `H s⁻¹ Q` and whose value at `h s⁻¹ q` is `σ(h) φ(q)`. -/
def coindMackeyExtend :
    ((σ.mackeyRep Q s).coind ((mackeySubgroup s H Q).subgroupOf Q).subtype).IntertwiningMap
      ((σ.coind H.subtype).comp Q.subtype) where
  toFun φ := ⟨σ.cosetExtension H.subtype (fun q : Q ↦ s⁻¹ * (q : G)) ⊥ φ.val, mem_coindV.2
    (σ.cosetExtension_mul_left H.subtype _ ⊥ φ.val (cosetCompatible_coindV_mackeyRep φ))⟩
  map_add' φ ψ := Subtype.ext <| funext <| σ.cosetExtension_add H.subtype _ ⊥ φ.val ψ.val
  map_smul' c φ := Subtype.ext <| funext <| σ.cosetExtension_smul H.subtype _ ⊥ c φ.val
  isIntertwining' q := LinearMap.ext fun φ ↦ Subtype.ext (cosetExtension_coind_apply φ q)

variable {σ Q s}

/-- The function underlying the extension by zero is `Representation.cosetExtension` along
`q ↦ s⁻¹ q`. -/
theorem coe_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    (σ.coindMackeyExtend Q s φ).val =
      σ.cosetExtension H.subtype (fun q : Q ↦ s⁻¹ * (q : G)) ⊥ φ.val :=
  (rfl)

/-- The extension by zero of `φ` takes the value `σ(h) φ(q)` at `h s⁻¹ q`. -/
@[simp]
theorem coindMackeyExtend_apply_mul
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) (h : H) (q : Q) :
    (σ.coindMackeyExtend Q s φ).val (h * s⁻¹ * q) = σ h (φ.val q) := by
  rw [coe_coindMackeyExtend, mul_assoc]
  exact σ.cosetExtension_mul_map H.subtype _ ⊥ φ.val (cosetCompatible_coindV_mackeyRep φ) h q

/-- The extension by zero vanishes off the double coset `H s⁻¹ Q`. -/
theorem coindMackeyExtend_apply_eq_zero
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) {g : G}
    (hg : ((g⁻¹ : G) : G ⧸ H) ∉ range (mackeyCoset s H Q)) :
    (σ.coindMackeyExtend Q s φ).val g = 0 := by
  rw [coe_coindMackeyExtend]
  refine σ.cosetExtension_eq_zero_of_not_exists H.subtype _ ⊥ φ.val fun ⟨h, q, e⟩ ↦
    hg ⟨((q⁻¹ : Q) : Q ⧸ _), ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at e
  rw [mackeyCoset_mk, QuotientGroup.eq, ← e]
  simp [mul_assoc]

/-- Restriction to a double coset undoes extension by zero from it. -/
@[simp]
theorem coindMackeyRes_coindMackeyExtend
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    σ.coindMackeyRes Q s (σ.coindMackeyExtend Q s φ) = φ :=
  Subtype.ext <| funext fun q ↦ by
    simpa using coindMackeyExtend_apply_mul φ 1 q

/-- Restriction to one double coset kills extension by zero from a different one. -/
theorem coindMackeyRes_coindMackeyExtend_of_ne {s' : G}
    (h : DoubleCoset.mk Q H s ≠ DoubleCoset.mk Q H s')
    (φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype) :
    σ.coindMackeyRes Q s' (σ.coindMackeyExtend Q s φ) = 0 :=
  Subtype.ext <| funext fun q ↦ by
    rw [coindMackeyRes_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact coindMackeyExtend_apply_eq_zero φ fun hs ↦
      h (doubleCosetMk_eq_of_mem_range_mackeyCoset hs ⟨((q⁻¹ : Q) : Q ⧸ _), by simp⟩)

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
