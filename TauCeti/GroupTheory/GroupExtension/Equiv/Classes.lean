/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Equiv.Cocycles
public import Mathlib.Algebra.Torsor.Defs
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# Equivalence classes of group extensions under kernel conjugation

For two group extensions of the same group by the same kernel,
`GroupExtension.equivConjSetoid` identifies equivalences up to conjugation by the kernel.

For a commutative kernel and an action induced by the target, with kernel and quotient in
`Type`, a reference equivalence gives two constructions in `GroupExtension.InducesAction`:

* `equivClassesH1` identifies these classes with first cohomology.
  `equivClassesH1_symm_H1π` computes the inverse by twisting the reference equivalence.
* `equivClassesTorsor` makes them a torsor. The difference of two classes is the class
  of their comparison cocycle, independent of the reference equivalence.
  `equivClassesH1_vadd` and `equivClassesTorsor_vsub_eq_sub` compute in these coordinates.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.8–2.9.
* The orbit description uses `MulAction.orbitRel`. The conjugacy relation follows
  `GroupExtension.IsConj.setoid` for splittings.
-/

public section

open groupCohomology

namespace GroupExtension

section

variable {Γ B E E' : Type*} [Group Γ] [Group B] [Group E] [Group E']
  (S : GroupExtension B E Γ) (T : GroupExtension B E' Γ)

/-- Equivalences of extensions modulo conjugation by the target kernel. -/
def equivConjSetoid : Setoid (S.Equiv T) :=
  letI := MulAction.compHom (E → E') (MulAut.conj.comp T.inl)
  Setoid.comap (fun f : S.Equiv T ↦ ⇑f) (MulAction.orbitRel B (E → E'))

/-- Two equivalences represent the same class exactly when they are kernel-conjugate. -/
-- This expands equality to an existential condition.
theorem equivConjSetoid_mk_eq_iff (f g : S.Equiv T) :
    Quotient.mk (S.equivConjSetoid T) f = Quotient.mk _ g ↔
      ∃ a : B, ∀ e, g e = MulAut.conj (T.inl a) (f e) := by
  let := MulAction.compHom (E → E') (MulAut.conj.comp T.inl)
  rw [Quotient.eq, equivConjSetoid, Setoid.comap_rel]
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  refine exists_congr fun a ↦ ?_
  rw [MulAction.compHom_smul_def, MonoidHom.comp_apply]
  exact eq_comm.trans funext_iff

end

namespace InducesAction

-- Mathlib's cocyclesOfIsMulCocycle₁ and H1 for the integral representation require Type.
variable {Γ B : Type} {E E' : Type*} [Group Γ] [CommGroup B] [Group E] [Group E']
  [MulDistribMulAction Γ B] {S : GroupExtension B E Γ} {T : GroupExtension B E' Γ}

/-- The equivalence with additive cocycles relative to a reference equivalence. -/
private noncomputable def comparison (hT : T.InducesAction) (f : S.Equiv T) :
    S.Equiv T ≃ cocycles₁ (Rep.ofMulDistribMulAction Γ B) :=
  (hT.equivCocycles f).trans (Equiv.subtypeEquivRight fun u ↦
    (mem_cocycles₁_iff (A := Rep.ofMulDistribMulAction Γ B) u).symm)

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
  rw [eq_comm, ← sub_eq_zero, ← map_sub, comparison_sub, H1π_eq_zero_iff_exists_forall]
  rw [← Quotient.eq, S.equivConjSetoid_mk_eq_iff]
  -- The additive coboundary equation for Additive B is the multiplicative one for B.
  exact hT.isMulCoboundary₁_equivCocycles_iff g k

/-- Every cohomology class arises from comparison with the given equivalence. -/
private theorem comparison_surjective (hT : T.InducesAction) (f : S.Equiv T) :
    Function.Surjective fun g ↦ H1π _ (hT.comparison f g) :=
  (H1π_surjective _).comp (hT.comparison f).surjective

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

/-- For the induced action, the inverse coordinate of a represented class is the class
of the reference equivalence twisted by its multiplicative cocycle. -/
-- Index on the equivalence alone so simp matches the coerced projection H1π.
@[simp]
theorem equivClassesH1_symm_H1π (hT : T.InducesAction) (f : S.Equiv T)
    (u : cocycles₁ (Rep.ofMulDistribMulAction Γ B)) :
    (hT.equivClassesH1 f).symm (no_index (H1π _ u)) =
      Quotient.mk _ ((hT.equivCocycles f).symm
        ⟨_, isMulCocycle₁_of_mem_cocycles₁ _ u.property⟩) := by
  rw [Equiv.symm_apply_eq, equivClassesH1_mk]
  -- The inverse comparison twists by the underlying multiplicative cocycle.
  exact congrArg (H1π (Rep.ofMulDistribMulAction Γ B)).hom
    ((hT.comparison f).apply_symm_apply u).symm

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

/-- For the induced action, translation adds the translating class to the coordinate. -/
@[simp]
theorem equivClassesH1_vadd (hT : T.InducesAction) (f : S.Equiv T)
    (a : H1 (Rep.ofMulDistribMulAction Γ B)) (x : Quotient (S.equivConjSetoid T)) :
    letI := hT.equivClassesTorsor f
    hT.equivClassesH1 f (a +ᵥ x) = a + hT.equivClassesH1 f x := by
  simp [Equiv.vadd_def]

/-- For the induced action, subtracting two classes subtracts their coordinates. -/
-- Prefer the reference-free formula below when both representatives are known.
@[simp low]
theorem equivClassesTorsor_vsub_eq_sub (hT : T.InducesAction) (f : S.Equiv T)
    (x y : Quotient (S.equivConjSetoid T)) :
    letI := hT.equivClassesTorsor f
    x -ᵥ y = hT.equivClassesH1 f x - hT.equivClassesH1 f y := by
  rfl

/-- With the action induced by the target, the difference of two classes is independent
of the reference equivalence and is represented by their comparison cocycle. -/
@[simp]
theorem equivClassesTorsor_vsub (hT : T.InducesAction) (f g k : S.Equiv T) :
    letI := hT.equivClassesTorsor f
    Quotient.mk (S.equivConjSetoid T) k -ᵥ Quotient.mk _ g =
      H1π _ (cocyclesOfIsMulCocycle₁ (hT.equivCocycles g k).property) := by
  rw [hT.equivClassesTorsor_vsub_eq_sub f, equivClassesH1_mk, equivClassesH1_mk]
  -- The private comparison packages the same cocycles in additive notation.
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
  rw [eq_comm, eq_vadd_iff_vsub_eq, hT.equivClassesTorsor_vsub f g k, eq_comm]

end InducesAction

end GroupExtension
