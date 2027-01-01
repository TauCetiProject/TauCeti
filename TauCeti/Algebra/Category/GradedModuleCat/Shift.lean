/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.LinearAlgebra.Graded.Shift

/-!
# Integer powers of the grading shift

The integer powers of the grading-shift autoequivalence agree, up to natural isomorphism, with
the explicit internal shifts `M{d}`. This comparison lets graded Hom computations made using
the pieces `(M{d})ₚ = M_{p-d}` enter graded Ext and Euler characteristics, which use powers of
an autoequivalence. No finiteness or projectivity assumptions are required. After forgetting the
grading, every power of the shift becomes the identity functor on underlying modules
(`TauCeti.GradedModuleCat.shiftPowCompToModuleCatIso`), identifying the underlying module of
`M{d}` with that of `M`. Properties preserved by isomorphisms, `shift 𝒜`, and its inverse
propagate to all explicit shifts `M{d}` via `TauCeti.GradedModuleCat.shiftObj_induction`.
The explicit internal shifts by opposite integers are inverse equivalences
(`TauCeti.GradedModuleCat.shiftFunctorEquivalence`) and adjoint functors
(`TauCeti.GradedModuleCat.shiftFunctorAdjunction`).

Being isomorphic up to an internal shift is an equivalence relation
(`TauCeti.GradedModuleCat.isoShiftSetoid`), so any family of graded modules contains a subfamily
representing each member exactly once up to shift
(`TauCeti.GradedModuleCat.exists_set_pairwise_isEmpty_iso_shiftObj`).

## References

* Năstăsescu--Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A)

section

variable {𝒜}

/-- Identify shifts first by `q` and then by `p` with the single shift by `p + q`. -/
noncomputable def totalShift (M : GradedModuleCat.{v} 𝒜) (p q : ℕ) :
    (M.shiftObj q).shiftObj p ≅ M.shiftObj (p + q : ℕ) :=
  ((shiftFunctorAddIso 𝒜 q p).app M) ≪≫
    eqToIso (congrArg M.shiftObj (by omega : (q : ℤ) + p = ↑(p + q)))

/-- Combining the two shifts preserves the underlying vectors. -/
@[simp↓] theorem totalShift_apply (M : GradedModuleCat.{v} 𝒜) (p q : ℕ) (x : M) :
    (totalShift M p q).hom.hom x = x := by
  simp only [totalShift, Iso.trans_hom, Iso.app_hom, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, eqToIso.hom, hom_shiftFunctorAddIso_hom_app, LinearMap.id_apply]
  exact LinearMap.congr_fun
    (hom_eqToHom_shiftObj 𝒜 M (by omega : (q : ℤ) + p = ↑(p + q))) x

end

/-- Shifting degrees by `n` is left adjoint to shifting degrees by `-n`. -/
def shiftFunctorAdjunction (n : ℤ) :
    shiftFunctor (𝒜 := 𝒜) n ⊣ shiftFunctor (-n) :=
  (shiftFunctorEquivalence 𝒜 n).toAdjunction

/-- The shift adjunction's unit is the corresponding equivalence component. -/
@[simp]
theorem shiftFunctorAdjunction_unit_app (n : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    (shiftFunctorAdjunction 𝒜 n).unit.app M =
      (shiftFunctorEquivalence 𝒜 n).unitIso.hom.app M := by
  simp [shiftFunctorAdjunction]

/-- The shift adjunction's counit is the corresponding equivalence component. -/
@[simp]
theorem shiftFunctorAdjunction_counit_app (n : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    (shiftFunctorAdjunction 𝒜 n).counit.app M =
      (shiftFunctorEquivalence 𝒜 n).counitIso.hom.app M := by
  simp [shiftFunctorAdjunction]

/-- The forward shift-adjunction comparison keeps the underlying linear map. -/
@[simp]
theorem hom_shiftFunctorAdjunction_homEquiv_apply (n : ℤ)
    {M N : GradedModuleCat.{v} 𝒜} (f : (shiftFunctor n).obj M ⟶ N) :
    (dsimp% only [shiftFunctor_obj]
      ((shiftFunctorAdjunction 𝒜 n).homEquiv M N f).hom) = f.hom := by
  rw [Adjunction.homEquiv_unit]
  rw [hom_comp]
  simp only [hom_shiftFunctor_map, shiftFunctorAdjunction_unit_app,
    hom_shiftFunctorEquivalence_unitIso_hom_app]
  rfl

/-- The inverse shift-adjunction comparison keeps the underlying linear map. -/
@[simp]
theorem hom_shiftFunctorAdjunction_homEquiv_symm_apply (n : ℤ)
    {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ (shiftFunctor (-n)).obj N) :
    (dsimp% only [shiftFunctor_obj]
      (((shiftFunctorAdjunction 𝒜 n).homEquiv M N).symm f).hom) = f.hom := by
  rw [Adjunction.homEquiv_counit]
  rw [hom_comp]
  simp only [hom_shiftFunctor_map, shiftFunctorAdjunction_counit_app,
    hom_shiftFunctorEquivalence_counitIso_hom_app]
  rfl

private def shiftPowNatIso : ∀ n : ℕ,
    ((shift 𝒜).powNat n).functor ≅ shiftFunctor (𝒜 := 𝒜) n
  | 0 => (shiftFunctorZeroIso 𝒜).symm
  | 1 => Iso.refl _
  | n + 2 =>
    Functor.isoWhiskerLeft _ (shiftPowNatIso (n + 1)) ≪≫
      shiftFunctorAddIso 𝒜 1 ((n + 1 : ℕ) : ℤ) ≪≫
        eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜))
          (by omega : 1 + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ)))

private def shiftInversePowNatIso : ∀ n : ℕ,
    ((shift 𝒜).symm.powNat n).functor ≅ shiftFunctor (𝒜 := 𝒜) (-(n : ℤ))
  | 0 => (shiftFunctorZeroIso 𝒜).symm
  | 1 => Iso.refl _
  | n + 2 =>
    Functor.isoWhiskerLeft _ (shiftInversePowNatIso (n + 1)) ≪≫
      shiftFunctorAddIso 𝒜 (-1) (-((n + 1 : ℕ) : ℤ)) ≪≫
        eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜))
          (by omega : -1 + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ)))

/-- The `d`-th integer power of the grading-shift autoequivalence is the explicit internal
shift by `d`. Its components compare the same graded module with two presentations of its
shifted grading. -/
def shiftPowIso : ∀ d : ℤ, ((shift 𝒜) ^ d).functor ≅ shiftFunctor (𝒜 := 𝒜) d
  | Int.ofNat n => shiftPowNatIso 𝒜 n
  | Int.negSucc n => shiftInversePowNatIso 𝒜 (n + 1)

/-- Morphisms into the categorical `d`-th power of the grading shift are linearly equivalent to
morphisms into the explicit internal shift by `d`. -/
def homShiftPowEquiv (P M : GradedModuleCat.{v} 𝒜) (d : ℤ) :
    (P ⟶ ((shift 𝒜) ^ d).functor.obj M) ≃ₗ[k] (P ⟶ M.shiftObj d) :=
  Linear.homCongr k (Iso.refl P) ((shiftPowIso 𝒜 d).app M)

@[simp]
theorem homShiftPowEquiv_apply (P M : GradedModuleCat.{v} 𝒜) (d : ℤ)
    (f : P ⟶ ((shift 𝒜) ^ d).functor.obj M) :
    homShiftPowEquiv 𝒜 P M d f = f ≫ (shiftPowIso 𝒜 d).hom.app M := by
  rw [homShiftPowEquiv]
  exact (Linear.homCongr_apply k _ _ f).trans (by simp)

@[simp]
theorem homShiftPowEquiv_symm_apply (P M : GradedModuleCat.{v} 𝒜) (d : ℤ)
    (f : P ⟶ M.shiftObj d) :
    (homShiftPowEquiv 𝒜 P M d).symm f = f ≫ (shiftPowIso 𝒜 d).inv.app M := by
  rw [homShiftPowEquiv]
  exact (Linear.homCongr_symm_apply k _ _ f).trans (by simp)

/-- Forgetting the grading identifies every integer power of the grading shift with the
identity functor on underlying modules. -/
def shiftPowCompToModuleCatIso (j : ℤ) :
    ((shift 𝒜) ^ j).functor ⋙ toModuleCat ≅ toModuleCat.{v} (𝒜 := 𝒜) :=
  Functor.isoWhiskerRight (shiftPowIso 𝒜 j) toModuleCat ≪≫ shiftFunctorCompToModuleCatIso j

/-- The components of `shiftPowCompToModuleCatIso` are the underlying maps of the components of
`shiftPowIso`. -/
@[simp]
theorem shiftPowCompToModuleCatIso_hom_app_hom (j : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftPowCompToModuleCatIso 𝒜 j).hom.app M).hom = ((shiftPowIso 𝒜 j).hom.app M).hom := by
  rw [shiftPowCompToModuleCatIso, Iso.trans_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    shiftFunctorCompToModuleCatIso_hom_app_hom]
  -- `LinearMap.id_comp` does not match syntactically: the identity is typed on the shifted
  -- carrier, whose module instances are those of `M` only up to unfolding `shiftObj`.
  rfl

/-- The inverse components of `shiftPowCompToModuleCatIso` are the underlying maps of the
inverse components of `shiftPowIso`. -/
@[simp]
theorem shiftPowCompToModuleCatIso_inv_app_hom (j : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftPowCompToModuleCatIso 𝒜 j).inv.app M).hom = ((shiftPowIso 𝒜 j).inv.app M).hom := by
  rw [shiftPowCompToModuleCatIso, Iso.trans_inv, NatTrans.comp_app, ModuleCat.hom_comp,
    shiftFunctorCompToModuleCatIso_inv_app_hom]
  -- As above, `LinearMap.comp_id` does not match the identity on the shifted carrier.
  rfl

variable {𝒜} in
/-- An isomorphism-invariant property of graded modules preserved by `shift 𝒜` and its inverse
holds on every explicit internal shift `X.shiftObj d` of an object satisfying it. -/
theorem shiftObj_induction (X : GradedModuleCat.{v} 𝒜)
    (P : GradedModuleCat.{v} 𝒜 → Prop)
    (hiso : ∀ ⦃M M' : GradedModuleCat.{v} 𝒜⦄, P M → (M ≅ M') → P M')
    (hfwd : ∀ ⦃M : GradedModuleCat.{v} 𝒜⦄, P M → P ((shift 𝒜).functor.obj M))
    (hinv : ∀ ⦃M : GradedModuleCat.{v} 𝒜⦄, P M → P ((shift 𝒜).inverse.obj M))
    (hX : P X) (d : ℤ) : P (X.shiftObj d) := by
  induction d using Int.induction_on with
  | zero => exact hiso hX ((shiftFunctorZeroIso 𝒜).app X).symm
  | succ n ih => exact hiso (hfwd ih) ((shiftFunctorAddIso 𝒜 n 1).app X)
  | pred n ih => exact hiso (hinv ih) ((shiftFunctorAddIso 𝒜 (-(n : ℤ)) (-1)).app X)

/-! ### Isomorphism up to shift -/

/-- The equivalence relation on graded modules of being isomorphic up to an internal shift. -/
def isoShiftSetoid : Setoid (GradedModuleCat.{v} 𝒜) where
  r M N := ∃ d, Nonempty (M ≅ N.shiftObj d)
  iseqv :=
    { refl := fun M ↦ ⟨0, ⟨((shiftFunctorZeroIso 𝒜).app M).symm⟩⟩
      symm := by
        rintro M N ⟨d, ⟨e⟩⟩
        exact ⟨-d, ⟨(shiftFunctorEquivalence 𝒜 d).unitIso.app N ≪≫
          (shiftFunctor (-d)).mapIso e.symm⟩⟩
      trans := by
        rintro M N P ⟨d, ⟨e⟩⟩ ⟨d', ⟨f⟩⟩
        exact ⟨d' + d, ⟨e ≪≫ (shiftFunctor d).mapIso f ≪≫ (shiftFunctorAddIso 𝒜 d' d).app P⟩⟩ }

variable {𝒜}

/-- Two graded modules are related by `isoShiftSetoid` exactly when the first is isomorphic to an
internal shift of the second. -/
theorem isoShiftSetoid_iff {M N : GradedModuleCat.{v} 𝒜} :
    isoShiftSetoid 𝒜 M N ↔ ∃ d, Nonempty (M ≅ N.shiftObj d) :=
  Iff.rfl

/-- **Representatives up to shift.** Every family of graded modules has a subfamily which is
pairwise non-isomorphic up to internal shift and contains, up to shift, every member of the
original family. -/
theorem exists_set_pairwise_isEmpty_iso_shiftObj {I : Type*} (M : I → GradedModuleCat.{v} 𝒜) :
    ∃ s : Set I, (∀ i, ∃ j : s, ∃ d, Nonempty (M i ≅ (M j).shiftObj d)) ∧
      Pairwise fun i j : s ↦ ∀ d, IsEmpty (M i ≅ (M j).shiftObj d) := by
  let r : Setoid I := (isoShiftSetoid 𝒜).comap M
  refine ⟨Set.range (@Quotient.out I r), fun i ↦ ⟨⟨_, Set.mem_range_self (⟦i⟧ : Quotient r)⟩, ?_⟩,
    ?_⟩
  · exact isoShiftSetoid_iff.1 (r.symm (Quotient.mk_out (s := r) i))
  · rintro ⟨_, q, rfl⟩ ⟨_, q', rfl⟩ hij d
    refine ⟨fun e ↦ hij (Subtype.ext (congrArg Quotient.out ?_))⟩
    exact Quotient.out_equiv_out.1 (isoShiftSetoid_iff.2 ⟨d, ⟨e⟩⟩)

end TauCeti.GradedModuleCat

namespace LinearMap

universe v v' uk uA

/-- Shifting the target graded module by `n` subtracts `n` from the degree measured in
its original grading. -/
@[simp]
theorem isHomogeneous_shiftObj_iff
    {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} {M : TauCeti.GradedModuleCat.{v} 𝒜}
    {N : TauCeti.GradedModuleCat.{v'} 𝒜} (f : M →ₗ[A] N) (n q : ℤ) :
    LinearMap.IsHomogeneous f M.grading.piece (N.shiftObj n).grading.piece q ↔
      LinearMap.IsHomogeneous f M.grading.piece N.grading.piece (q - n) := by
  -- `shiftObj n` uses the internal shift by `-n`, opposite to the family-shift convention.
  have hpiece : (N.shiftObj n).grading.piece = TauCeti.Graded.shift N.grading.piece (-n) := by
    funext p
    rw [TauCeti.InternalGrading.shift_piece, TauCeti.Graded.shift_apply]
  rw [hpiece, LinearMap.isHomogeneous_shift_target_iff, sub_eq_add_neg]

end LinearMap
