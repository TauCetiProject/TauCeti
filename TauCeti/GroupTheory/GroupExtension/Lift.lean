/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.Algebra.Group.Units.Basic

/-!
# Homomorphisms out of a group extension

A homomorphism out of an extension is determined by its values on the kernel and on a
normalized section. The two compatibility conditions are conjugation of the kernel and
the section's factor-set multiplication law. This universal property also applies to
monoid targets, such as the endomorphisms of a module, without first constructing inverses.

For a section `s` with `s 1 = 1` this gives a bijection between the homomorphisms `ρ : E →* H` and
the pairs `(π, u)` that satisfy these conditions: `π` is the restriction of `ρ` to the kernel, and
`u q = ρ (s q)`. When `H` is the endomorphism monoid of a vector space, these pairs are the objects
of the equivariantization of the representations of the kernel under `Q`.

A homomorphism out of `E` that is trivial on the kernel comes from a homomorphism out of `Q`.

## Main definitions

* `GroupExtension.Section.lift`: the homomorphism given by a compatible pair, for `s 1 = 1`.
* `GroupExtension.Section.LiftData`: the compatible pairs `(π, u)`.
* `GroupExtension.Section.liftDataEquiv`: the bijection, for `s 1 = 1`.

## Main results

* `GroupExtension.exists_comp_rightHom_eq_iff`: a homomorphism out of `E` factors through the
  projection to `Q` exactly when it is trivial on the kernel.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Exercise 4.15.3.
-/

public section

/-- A homomorphism from the middle group of an extension to a monoid factors through the projection
to the quotient exactly when it is trivial on the kernel. -/
theorem GroupExtension.exists_comp_rightHom_eq_iff {K E Q H : Type*} [Group K] [Group E] [Group Q]
    [Monoid H] (S : GroupExtension K E Q) {φ : E →* H} :
    (∃ ψ : Q →* H, ψ.comp S.rightHom = φ) ↔ S.inl.range ≤ φ.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ _ ⟨n, rfl⟩
    simp
  · refine ⟨(QuotientGroup.lift _ φ h).comp S.quotientRangeInlEquivRight.symm.toMonoidHom, ?_⟩
    ext e
    have he : S.quotientRangeInlEquivRight.symm (S.rightHom e) = (e : E ⧸ S.inl.range) := by
      rw [MulEquiv.symm_apply_eq]
      simp [GroupExtension.quotientRangeInlEquivRight]
    simp [he]

namespace GroupExtension.Section

open TauCeti.GroupExtension

variable {K E Q H : Type*} [Group K] [Group E] [Group Q] [Monoid H]
  {S : GroupExtension K E Q} (s : S.Section) (hs : s 1 = 1)
  (f : K →* H) (u : Q → H) (hu : u 1 = 1)
  (hconj : ∀ q d, u q * f d = f (S.conjAct (s q) d) * u q)
  (hmul : ∀ q r, u q * u r = f (factorSetFun s (q, r)) * u (q * r))

/-- Every element factors as a kernel element followed by its section representative. -/
theorem exists_eq_inl_mul_section (e : E) :
    ∃ d : K, e = S.inl d * s (S.rightHom e) :=
  S.exists_eq_inl_mul_of_rightHom_eq (s.rightHom_section _).symm

/-- A homomorphism `φ` of extensions inducing `β` on the quotient groups sends the value of a
section `s` at `q` to the value of any section `s'` of the target at `β q`, up to a kernel
element on the left. -/
theorem exists_map_section_eq_inl_mul {K' E' Q' : Type*} [Group K'] [Group E'] [Group Q']
    {S' : GroupExtension K' E' Q'} (s' : S'.Section) (φ : E →* E') (β : Q →* Q')
    (hright : S'.rightHom.comp φ = β.comp S.rightHom) (q : Q) :
    ∃ d, φ (s q) = S'.inl d * s' (β q) := by
  obtain ⟨d, hd⟩ := s'.exists_eq_inl_mul_section (φ (s q))
  exact ⟨d, by rwa [s.rightHom_map_section φ β hright] at hd⟩

/-- Extend compatible kernel and section maps to a homomorphism on the whole extension. -/
noncomputable def lift : E →* H := by
  classical
  choose d hd using exists_eq_inl_mul_section s
  have hcoord (a : K) (q : Q) : d (S.inl a * s q) = a := by
    apply S.inl_injective
    have h := hd (S.inl a * s q)
    simpa only [map_mul, S.rightHom_inl, rightHom_section, one_mul,
      mul_left_inj] using h.symm
  refine
    { toFun := fun e => f (d e) * u (S.rightHom e)
      map_one' := ?_
      map_mul' := ?_ }
  · have hd1 : d 1 = 1 := by
      apply S.inl_injective
      simpa [hs] using (hd 1).symm
    simp [hd1, hu]
  · intro e e'
    obtain ⟨a, ha⟩ := exists_eq_inl_mul_section s e
    obtain ⟨b, hb⟩ := exists_eq_inl_mul_section s e'
    let q := S.rightHom e
    let r := S.rightHom e'
    have he : e * e' = S.inl (a * S.conjAct (s q) b * factorSetFun s (q, r)) * s (q * r) := by
      rw [ha, hb]
      exact s.inl_mul_section_mul_inl_mul_section a b q r
    rw [he, hcoord]
    simp only [map_mul, S.rightHom_inl, rightHom_section, one_mul]
    rw [ha, hb, hcoord, hcoord]
    simp only [map_mul, S.rightHom_inl, rightHom_section, one_mul]
    calc
      _ = f a * ((f (S.conjAct (s q) b) * u q) * u r) := by
        simp only [mul_assoc]
        rw [← hmul]
      _ = _ := by rw [← hconj]; simp [q, r, mul_assoc]

private theorem lift_inl_mul (d : K) (q : Q) :
    lift s hs f u hu hconj hmul (S.inl d * s q) = f d * u q := by
  classical
  simp only [lift, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  · congr 1
    apply S.inl_injective
    have h := (exists_eq_inl_mul_section s (S.inl d * s q)).choose_spec
    simpa only [map_mul, S.rightHom_inl, rightHom_section, one_mul, mul_left_inj] using h.symm
  · simp

/-- The lift restricts to the given kernel homomorphism. -/
@[simp]
theorem lift_inl (d : K) : lift s hs f u hu hconj hmul (S.inl d) = f d := by
  simpa [hs, hu] using lift_inl_mul s hs f u hu hconj hmul d 1

/-- The lift takes the prescribed values on the section. -/
@[simp]
theorem lift_section (q : Q) : lift s hs f u hu hconj hmul (s q) = u q := by
  simpa using lift_inl_mul s hs f u hu hconj hmul 1 q

/-- Kernel and section values determine a homomorphism out of the extension. -/
theorem hom_ext {F F' : E →* H} (hf : ∀ d, F (S.inl d) = F' (S.inl d))
    (hu : ∀ q, F (s q) = F' (s q)) : F = F' := by
  ext e
  obtain ⟨d, hd⟩ := exists_eq_inl_mul_section s e
  rw [hd, map_mul, map_mul, hf, hu]

/-- **The data of a lift** from the kernel to the whole extension: a homomorphism `π` on the kernel
and elements `u q` that satisfy `u 1 = 1`, the conjugation law and the factor-set law. The elements
`u q` are automatically units, see `GroupExtension.Section.LiftData.isUnit_u`. -/
@[ext]
structure LiftData (H : Type*) [Monoid H] where
  /-- The homomorphism on the kernel. -/
  toMonoidHom : K →* H
  /-- The value at the section representative of an element of the quotient. -/
  u : Q → H
  u_one : u 1 = 1
  u_mul_map (q : Q) (d : K) : u q * toMonoidHom d = toMonoidHom (S.conjAct (s q) d) * u q
  u_mul_u (q r : Q) : u q * u r = toMonoidHom (factorSetFun s (q, r)) * u (q * r)

attribute [simp] LiftData.u_one

variable {s} in
/-- The elements `u q` of lifting data are units. -/
@[simp]
theorem LiftData.isUnit_u (π : s.LiftData H) (q : Q) : IsUnit (π.u q) := by
  have h (r t : Q) (hrt : r * t = 1) : IsUnit (π.u r * π.u t) := by
    rw [π.u_mul_u, hrt, π.u_one, mul_one]
    exact (Group.isUnit _).map π.toMonoidHom
  exact TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul (h q⁻¹ q (inv_mul_cancel q))
    (h q q⁻¹ (mul_inv_cancel q))

/-- **Homomorphisms out of an extension.** For a section `s` with `s 1 = 1`, the homomorphisms
`ρ : E →* H` correspond to the lifting data: `π` is the restriction of `ρ` to the kernel, and
`u q = ρ (s q)`. The inverse is `GroupExtension.Section.lift`. -/
noncomputable def liftDataEquiv : (E →* H) ≃ s.LiftData H where
  toFun ρ :=
    { toMonoidHom := ρ.comp S.inl
      u q := ρ (s q)
      u_one := by rw [hs, map_one]
      u_mul_map q d := by
        simp only [MonoidHom.comp_apply, inl_conjAct_comm, ← map_mul, inv_mul_cancel_right]
      u_mul_u q r := by
        simp only [MonoidHom.comp_apply, ← map_mul, section_mul] }
  invFun π := s.lift hs π.toMonoidHom π.u π.u_one π.u_mul_map π.u_mul_u
  left_inv ρ := s.hom_ext (by simp) (by simp)
  right_inv π := by ext <;> simp

@[simp]
theorem liftDataEquiv_apply_toMonoidHom (ρ : E →* H) :
    (s.liftDataEquiv hs ρ).toMonoidHom = ρ.comp S.inl :=
  (rfl)

@[simp]
theorem liftDataEquiv_apply_u (ρ : E →* H) (q : Q) : (s.liftDataEquiv hs ρ).u q = ρ (s q) :=
  (rfl)

@[simp]
theorem liftDataEquiv_symm_apply (π : s.LiftData H) :
    (s.liftDataEquiv hs).symm π =
      s.lift hs π.toMonoidHom π.u π.u_one π.u_mul_map π.u_mul_u :=
  (rfl)

end GroupExtension.Section
