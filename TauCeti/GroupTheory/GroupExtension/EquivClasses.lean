/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.EquivCocycles
public import Mathlib.Algebra.Torsor.Defs

/-!
# Equivalence classes of group extensions under kernel conjugation

For two group extensions of the same group by the same kernel,
`GroupExtension.equivConjSetoid` identifies equivalences up to conjugation by the kernel.

For a commutative kernel and an action induced by the target, with kernel and quotient in
`Type`, a reference equivalence gives two constructions in `GroupExtension.InducesAction`:

* `equivClassesH1` identifies these classes with first cohomology.
* `equivClassesTorsor` makes them a torsor. The difference of two classes is the class
  of their comparison cocycle, independent of the reference equivalence.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.8–2.9.
* The conjugacy relation follows `GroupExtension.IsConj.setoid` for splittings.
-/

public section

open groupCohomology

namespace GroupExtension

section

variable {Γ B E E' : Type*} [Group Γ] [Group B] [Group E] [Group E']
  (S : GroupExtension B E Γ) (T : GroupExtension B E' Γ)

/-- Equivalences of extensions modulo conjugation by the target kernel. -/
def equivConjSetoid : Setoid (S.Equiv T) where
  r f g := ∃ a : B, ∀ e, g e = MulAut.conj (T.inl a) (f e)
  iseqv := by
    constructor
    · exact fun f ↦ ⟨1, by simp⟩
    · rintro f g ⟨a, ha⟩
      refine ⟨a⁻¹, fun e ↦ ?_⟩
      simp only [ha, map_inv, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    · rintro f g k ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨b * a, fun e ↦ by rw [hb, ha, map_mul, map_mul, MulAut.mul_apply]⟩

/-- Two equivalences represent the same class exactly when they are kernel-conjugate. -/
-- This expands equality to an existential condition.
theorem equivConjSetoid_mk_eq_iff (f g : S.Equiv T) :
    Quotient.mk (S.equivConjSetoid T) f = Quotient.mk _ g ↔
      ∃ a : B, ∀ e, g e = MulAut.conj (T.inl a) (f e) :=
  Quotient.eq

end

namespace InducesAction

-- Mathlib's cocyclesOfIsMulCocycle₁ and H1 for the integral representation require Type.
variable {Γ B : Type} {E E' : Type*} [Group Γ] [CommGroup B] [Group E] [Group E']
  [MulDistribMulAction Γ B] {S : GroupExtension B E Γ} {T : GroupExtension B E' Γ}

/-- The cocycle relative to a reference equivalence in additive notation. -/
private noncomputable def comparison (hT : T.InducesAction) (f g : S.Equiv T) :
    cocycles₁ (Rep.ofMulDistribMulAction Γ B) :=
  cocyclesOfIsMulCocycle₁ (hT.equivCocycles f g).property

/-- Subtraction eliminates a common reference equivalence. -/
private theorem comparison_sub (hT : T.InducesAction) (f g k : S.Equiv T) :
    hT.comparison f k - hT.comparison f g = hT.comparison g k := by
  apply Subtype.ext
  funext γ
  obtain ⟨e, rfl⟩ := S.rightHom_surjective γ
  -- Subtraction in the additive representation is division in the kernel.
  change (hT.equivCocycles f k).val _ / (hT.equivCocycles f g).val _ =
    (hT.equivCocycles g k).val (S.rightHom e)
  apply T.inl_injective
  simp only [map_div, inl_equivCocycles_apply, div_div_div_cancel_right]

/-- Two comparison cocycles have the same class exactly for conjugate equivalences. -/
private theorem comparison_eq_iff (hT : T.InducesAction) (f g k : S.Equiv T) :
    H1π _ (hT.comparison f g) = H1π _ (hT.comparison f k) ↔
      (S.equivConjSetoid T).r g k := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, comparison_sub, H1π_eq_zero_iff]
  refine Iff.trans ?_ (hT.isMulCoboundary₁_equivCocycles_iff g k)
  exact ⟨fun h ↦ isMulCoboundary₁_of_mem_coboundaries₁ _ h,
    fun h ↦ (coboundariesOfIsMulCoboundary₁ h).property⟩

/-- Every cohomology class arises from comparison with the given equivalence. -/
private theorem comparison_surjective (hT : T.InducesAction) (f : S.Equiv T) :
    Function.Surjective fun g ↦ H1π _ (hT.comparison f g) := by
  intro x
  induction x using H1_induction_on with
  | _ u =>
    obtain ⟨g, hg⟩ := (hT.equivCocycles f).surjective
      ⟨_, isMulCocycle₁_of_mem_cocycles₁ _ u.property⟩
    -- The round trip between additive and multiplicative cocycles is definitional.
    exact ⟨g, congrArg (fun z : {z : Γ → B // IsMulCocycle₁ z} ↦
      H1π _ (cocyclesOfIsMulCocycle₁ z.property)) hg⟩

/-- If the target induces the given action, a reference equivalence identifies the
kernel-conjugacy classes of equivalences with first cohomology. -/
noncomputable def equivClassesH1 (hT : T.InducesAction) (f : S.Equiv T) :
    Quotient (S.equivConjSetoid T) ≃ H1 (Rep.ofMulDistribMulAction Γ B) :=
  (Quotient.congrRight fun g k ↦ (hT.comparison_eq_iff f g k).symm).trans
    (Setoid.quotientKerEquivOfSurjective _ (hT.comparison_surjective f))

/-- The coordinate of a class is the cohomology class of its comparison cocycle. -/
@[simp]
theorem equivClassesH1_mk (hT : T.InducesAction) (f g : S.Equiv T) :
    hT.equivClassesH1 f (Quotient.mk _ g) =
      H1π _ (cocyclesOfIsMulCocycle₁ (hT.equivCocycles f g).property) :=
  by rfl

/-- Given an equivalence and the action induced by the target, transport the translation
action of first cohomology to the kernel-conjugacy classes of equivalences. -/
@[instance_reducible]
noncomputable def equivClassesTorsor (hT : T.InducesAction) (f : S.Equiv T) :
    AddTorsor (H1 (Rep.ofMulDistribMulAction Γ B)) (Quotient (S.equivConjSetoid T)) where
  toAddAction := (hT.equivClassesH1 f).addAction _
  nonempty := ⟨Quotient.mk _ f⟩
  vsub x y := hT.equivClassesH1 f x - hT.equivClassesH1 f y
  vsub_vadd' x y := by simp [Equiv.vadd_def]
  vadd_vsub' a x := by simp [Equiv.vadd_def]

/-- With the action induced by the target, the difference of two classes is independent
of the reference equivalence and is represented by their comparison cocycle. -/
@[simp]
theorem equivClassesTorsor_vsub (hT : T.InducesAction) (f g k : S.Equiv T) :
    letI := hT.equivClassesTorsor f
    Quotient.mk (S.equivConjSetoid T) k -ᵥ Quotient.mk _ g =
      H1π _ (cocyclesOfIsMulCocycle₁ (hT.equivCocycles g k).property) := by
  -- The transported subtraction is subtraction in the chosen coordinates.
  change H1π _ (hT.comparison f k) - H1π _ (hT.comparison f g) = H1π _ (hT.comparison g k)
  rw [← map_sub, comparison_sub]

/-- For the induced action, translation from one class to another is characterized by
the comparison cocycle of their representatives, regardless of the reference equivalence. -/
-- This exchanges equality in the quotient for equality in cohomology.
theorem equivClassesTorsor_vadd_eq_iff (hT : T.InducesAction) (f g k : S.Equiv T)
    (a : H1 (Rep.ofMulDistribMulAction Γ B)) :
    letI := hT.equivClassesTorsor f
    a +ᵥ Quotient.mk (S.equivConjSetoid T) g = Quotient.mk _ k ↔
      a = H1π _ (cocyclesOfIsMulCocycle₁ (hT.equivCocycles g k).property) := by
  let := hT.equivClassesTorsor f
  rw [← hT.equivClassesTorsor_vsub f g k]
  constructor
  · intro h
    rw [← h, vadd_vsub]
  · rintro rfl
    exact vsub_vadd _ _

end InducesAction

end GroupExtension
