/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1.Transfer
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.ProjectionFormula
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.TensorAction
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.BassK1

/-!
# The action of `K₀` of a commutative ring on `K₁` of an algebra

Let `A` be a commutative ring and `B` a possibly noncommutative `A`-algebra. Tensoring an
automorphism `a` of a finitely generated projective right `B`-module `X` with a finitely generated
projective `A`-module `P` gives an automorphism `a ⊗ 1` of `X ⊗[A] P`, and this makes `K₁(B)` a
module over the commutative ring `K₀(A)`:

```text
[P] • [X, a] = [X ⊗[A] P, a ⊗ 1].
```

As a module structure, the action is biadditive, `0` acts as zero, `[A] = 1` acts as the identity,
and acting by `[P]` and then by `[Q]` is acting by `[P ⊗[A] Q]`. In multiplicative notation for
`K₁(B)`, a free module of rank `n` acts as `x ↦ xⁿ`.

The action is compatible with change of rings. For a homomorphism `f : B → C` of `A`-algebras, the
induced map `f^* : K₁(B) → K₁(C)` is `K₀(A)`-linear, and so is the transfer `f_* : K₁(C) → K₁(B)`
when it is defined. For commutative rings `A → A'` and an `A'`-algebra `B`, the action of `K₀(A)` on
`K₁(B)` is the action of `K₀(A')` restricted along `K₀(A) → K₀(A')`. For a finite projective
`A`-algebra `B` and the transfer from `K₁(B)` to `K₁(A)` there are the **projection formulas**

```text
f_* (f^* x) = [B] • x,        f_* (y • f^* x) = f_* y • x,        f_* (f^* r • z) = r • f_* z
```

for `x ∈ K₁(A)`, `r ∈ K₀(A)`, `y ∈ K₀(B)` and `z ∈ K₁(B)`, where `B` is assumed commutative in the
last two. In particular `f_* (f^* x) = x ^ n` if `B` is free of rank `n` over `A`; for instance,
extension along the diagonal `k → k × k` followed by the transfer sends `x` to `x²`.

The group `K₁(B)` is written multiplicatively as `TauCeti.AlgebraicK1 B`, so the module structure is
on `Additive (AlgebraicK1 B)`.

## Main definitions

* `TauCeti.AlgebraicK1.instModuleSplitK0`: the `K₀(A)`-module structure on `K₁(B)`.

## Main results

* `TauCeti.AlgebraicK1.splitK0_of_smul_bassK1Equiv_of`: `[P] • [X, a] = [X ⊗[A] P, a ⊗ 1]`.
* `TauCeti.AlgebraicK1.splitK0_of_smul_of_basis`: a free module of rank `n` acts as multiplication
  by `n`.
* `TauCeti.AlgebraicK1.toAdditive_map_smul`, `RingHom.algebraicK1Transfer_smul`: `f^*` and `f_*` are
  `K₀(A)`-linear.
* `TauCeti.AlgebraicK1.splitK0Extend_smul`: compatibility with extension of the base ring `A`.
* `RingHom.algebraicK1Transfer_map`: `f_* (f^* x) = [B] • x`;
  `RingHom.algebraicK1Transfer_map_of_basis` is the case of a free algebra.
* `RingHom.algebraicK1Transfer_smul_map`, `RingHom.algebraicK1Transfer_extend_smul`: the projection
  formulas for a commutative algebra.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §1,
  1.6.1 (p. 185) for the action of `K₀(R)` on `K₁(R)`, and Lemma 1.7 for the transfer.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction TauCeti

universe u

attribute [local instance] FiniteProjectiveModules.tensorLeftAction

namespace TauCeti.AlgebraicK1

section Action

variable (A : Type u) [CommRing A] (B : Type u) [Ring B] [Algebra A B]

/-- **`K₀` of a commutative ring acts on `K₁` of an algebra.** For a commutative ring `A` and an
`A`-algebra `B`, the class of a finitely generated projective `A`-module `P` sends the class of an
automorphism `a` of a finitely generated projective right `B`-module `X` to the class of the
automorphism `a ⊗ 1` of `X ⊗[A] P` (`TauCeti.AlgebraicK1.splitK0_of_smul_bassK1Equiv_of`). -/
instance instModuleSplitK0 :
    Module (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) (Additive (AlgebraicK1 B)) :=
  (FiniteProjectiveRight.bassK1Equiv B).symm.module _

variable {A B}

/-- The comparison of Bass's `K₁` with algebraic `K₁` is linear over `K₀(A)`. -/
theorem _root_.TauCeti.FiniteProjectiveRight.bassK1Equiv_smul
    (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory)
    (x : BassK1 (FiniteProjectiveRight B)) :
    FiniteProjectiveRight.bassK1Equiv B (r • x) =
      r • FiniteProjectiveRight.bassK1Equiv B x := by
  -- The module structure is transported along the comparison, so `r • y` is by definition the image
  -- of `r` acting on the preimage of `y`.
  change _ = FiniteProjectiveRight.bassK1Equiv B
    (r • (FiniteProjectiveRight.bassK1Equiv B).symm (FiniteProjectiveRight.bassK1Equiv B x))
  rw [AddEquiv.symm_apply_apply]

/-- **The action on classes.** `[P] • [X, a] = [X ⊗[A] P, a ⊗ 1]`. -/
theorem splitK0_of_smul_bassK1Equiv_of (P : (finiteProjectiveModules A).FullSubcategory)
    {X : FiniteProjectiveRight B} (a : X ≅ X) :
    SplitK0.of.{u} P • FiniteProjectiveRight.bassK1Equiv B (BassK1.of a) =
      FiniteProjectiveRight.bassK1Equiv B
        (BassK1.of ((actionLeft (FiniteProjectiveRight B) P).mapIso a)) := by
  rw [← FiniteProjectiveRight.bassK1Equiv_smul, BassK1.of_smul_of]

/-- **Free modules act by powers.** The class of an `A`-module with a basis of `n` elements acts on
`K₁(B)` as multiplication by `n`, that is as `x ↦ xⁿ` in multiplicative notation. -/
theorem splitK0_of_smul_of_basis {ι : Type*} [Fintype ι]
    {P : (finiteProjectiveModules A).FullSubcategory} (b : Module.Basis ι A P.obj)
    (x : Additive (AlgebraicK1 B)) : SplitK0.of.{u} P • x = Fintype.card ι • x := by
  rw [SplitK0.of_eq_nsmul_of_linearEquiv_fin (R' := finiteProjectiveModulesRegular A)
      (b.reindex (Fintype.equivFin ι)).equivFun (.refl _ _),
    FiniteProjectiveModules.splitK0_of_finiteProjectiveModulesRegular, smul_assoc, one_smul]

/-- A property of classes in `K₁(B)` can be checked on the images of classes in Bass's `K₁`. -/
private theorem induction_bassK1 {motive : Additive (AlgebraicK1 B) → Prop}
    (h : ∀ x, motive (FiniteProjectiveRight.bassK1Equiv B x)) (x : Additive (AlgebraicK1 B)) :
    motive x :=
  (FiniteProjectiveRight.bassK1Equiv B).surjective.forall.2 h x

/-- **The map on `K₁` induced by a homomorphism of `A`-algebras is `K₀(A)`-linear.** -/
theorem toAdditive_map_smul {C : Type u} [Ring C] [Algebra A C] (f : B →ₐ[A] C)
    (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) (x : Additive (AlgebraicK1 B)) :
    (AlgebraicK1.map (f : B →+* C)).toAdditive (r • x) =
      r • (AlgebraicK1.map (f : B →+* C)).toAdditive x := by
  induction x using induction_bassK1 with | _ x
  rw [← FiniteProjectiveRight.bassK1Equiv_smul, ← FiniteProjectiveRight.bassK1Equiv_bassK1Map,
    ← FiniteProjectiveRight.bassK1Equiv_bassK1Map, ← FiniteProjectiveRight.bassK1Equiv_smul]
  exact congrArg _ <| BassK1.map_smul_eq_smul_map (AddMonoidHom.id _) _
    (fun P ↦ ⟨P, rfl, ⟨FiniteProjectiveModules.actionLeftCompExtendScalarsIso (AlgHom.op f) P⟩⟩) r x

/-- **Extension of the base ring.** For commutative rings `A → A'` and an `A'`-algebra `B`, a class
in `K₀(A)` acts on `K₁(B)` as its image in `K₀(A')` does. -/
theorem splitK0Extend_smul {A' : Type u} [CommRing A'] [Algebra A A'] [Algebra A' B]
    [IsScalarTower A A' B]
    (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) (x : Additive (AlgebraicK1 B)) :
    (algebraMap A A').finiteProjectiveModulesSplitK0Extend r • x = r • x := by
  induction x using induction_bassK1 with | _ x
  have h := BassK1.map_smul_eq_smul_map
    (algebraMap A A').finiteProjectiveModulesSplitK0Extend.toAddMonoidHom
    (𝟭 (FiniteProjectiveRight B)) (fun P ↦ ⟨_, RingHom.finiteProjectiveModulesSplitK0Extend_of _ P,
      ⟨Functor.rightUnitor _ ≪≫
        (FiniteProjectiveModules.actionLeftExtendScalarsIso Bᵐᵒᵖ P).symm ≪≫
          (Functor.leftUnitor _).symm⟩⟩) r x
  rw [BassK1.map_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply] at h
  rw [← FiniteProjectiveRight.bassK1Equiv_smul, ← FiniteProjectiveRight.bassK1Equiv_smul]
  exact congrArg _ h.symm

end Action

end TauCeti.AlgebraicK1

namespace RingHom

section Linear

variable {A B C : Type u} [CommRing A] [Ring B] [Ring C] [Algebra A B] [Algebra A C]
  (f : B →ₐ[A] C)
  (hfin : letI := (RingHom.op (f : B →+* C)).toModule; Module.Finite Bᵐᵒᵖ Cᵐᵒᵖ)
  (hproj : letI := (RingHom.op (f : B →+* C)).toModule; Module.Projective Bᵐᵒᵖ Cᵐᵒᵖ)

/-- **The transfer on `K₁` along a homomorphism of `A`-algebras is `K₀(A)`-linear.** -/
theorem algebraicK1Transfer_smul (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory)
    (x : Additive (AlgebraicK1 C)) :
    ((f : B →+* C).algebraicK1Transfer hfin hproj).toAdditive (r • x) =
      r • ((f : B →+* C).algebraicK1Transfer hfin hproj).toAdditive x := by
  obtain ⟨x, rfl⟩ := (FiniteProjectiveRight.bassK1Equiv C).surjective x
  have h (y : BassK1 (FiniteProjectiveRight C)) :=
    ((f : B →+* C).bassK1Equiv_bassK1Map_restrictScalars hfin hproj y).symm
  rw [← FiniteProjectiveRight.bassK1Equiv_smul]
  refine (h _).trans (.trans ?_ (congrArg (r • ·) (h x)).symm)
  rw [← FiniteProjectiveRight.bassK1Equiv_smul]
  exact congrArg _ <| BassK1.map_smul_eq_smul_map (AddMonoidHom.id _)
    ((RingHom.op (f : B →+* C)).finiteProjectiveModulesRestrictScalars hfin hproj)
    (fun P ↦ ⟨P, rfl, ⟨FiniteProjectiveModules.actionLeftCompRestrictScalarsIso (AlgHom.op f) P
      hfin hproj⟩⟩) r x

end Linear

section Projection

variable {A B : Type u} [CommRing A] [Ring B] [Algebra A B]
  (hfin : letI := (RingHom.op (algebraMap A B)).toModule; Module.Finite Aᵐᵒᵖ Bᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap A B)).toModule; Module.Projective Aᵐᵒᵖ Bᵐᵒᵖ)

/-- **Transfer after extension of scalars.** For a finite projective algebra `B` over a commutative
ring `A`, the composite `K₁(A) → K₁(B) → K₁(A)` is the action of the class `[B] ∈ K₀(A)`. -/
theorem algebraicK1Transfer_map [Module.Finite A B] [Module.Projective A B]
    (x : Additive (AlgebraicK1 A)) :
    ((algebraMap A B).algebraicK1Transfer hfin hproj).toAdditive
        ((AlgebraicK1.map (algebraMap A B)).toAdditive x) =
      SplitK0.of.{u} (FiniteProjectiveModules.of A B) • x := by
  obtain ⟨x, rfl⟩ := (FiniteProjectiveRight.bassK1Equiv A).surjective x
  rw [← FiniteProjectiveRight.bassK1Equiv_bassK1Map, ← FiniteProjectiveRight.bassK1Equiv_smul]
  refine ((algebraMap A B).bassK1Equiv_bassK1Map_restrictScalars hfin hproj _).symm.trans
    (congrArg _ ?_)
  rw [BassK1.of_smul, ← AddMonoidHom.comp_apply, ← BassK1.map_comp,
    BassK1.map_congr _ (FiniteProjectiveModules.extendScalarsCompRestrictScalarsIso A B hfin hproj)]

/-- **Transfer after extension of scalars along a free algebra.** If an algebra `B` over a
commutative ring `A` has a basis of `n` elements, then the composite `K₁(A) → K₁(B) → K₁(A)` is
`x ↦ xⁿ`. -/
theorem algebraicK1Transfer_map_of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι A B)
    (x : AlgebraicK1 A) :
    (algebraMap A B).algebraicK1Transfer hfin hproj (AlgebraicK1.map (algebraMap A B) x) =
      x ^ Fintype.card ι := by
  have : Module.Finite A B := .of_basis b
  have : Module.Projective A B := .of_basis b
  exact congrArg Additive.toMul <| (algebraicK1Transfer_map hfin hproj (.ofMul x)).trans
    (AlgebraicK1.splitK0_of_smul_of_basis (P := FiniteProjectiveModules.of A B) b _)

end Projection

section ProjectionComm

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (hfin : letI := (RingHom.op (algebraMap A B)).toModule; Module.Finite Aᵐᵒᵖ Bᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap A B)).toModule; Module.Projective Aᵐᵒᵖ Bᵐᵒᵖ)

/-- **The projection formula, for classes extended from `K₀(A)`.** For a commutative finite
projective `A`-algebra `B`, `f_* (f^* r • x) = r • f_* x` for `r ∈ K₀(A)` and `x ∈ K₁(B)`. -/
theorem algebraicK1Transfer_extend_smul
    (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) (x : Additive (AlgebraicK1 B)) :
    ((algebraMap A B).algebraicK1Transfer hfin hproj).toAdditive
        ((algebraMap A B).finiteProjectiveModulesSplitK0Extend r • x) =
      r • ((algebraMap A B).algebraicK1Transfer hfin hproj).toAdditive x := by
  rw [AlgebraicK1.splitK0Extend_smul]
  exact algebraicK1Transfer_smul (Algebra.ofId A B) hfin hproj r x

/-- **The projection formula, for classes extended from `K₁(A)`.** For a commutative finite
projective `A`-algebra `B`, `f_* (y • f^* x) = f_* y • x` for `y ∈ K₀(B)` and `x ∈ K₁(A)`, where
`f_* y` is the transfer on projective `K₀`. -/
theorem algebraicK1Transfer_smul_map
    (hfin' : letI := (algebraMap A B).toModule; Module.Finite A B)
    (hproj' : letI := (algebraMap A B).toModule; Module.Projective A B)
    (y : SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) (x : Additive (AlgebraicK1 A)) :
    ((algebraMap A B).algebraicK1Transfer hfin hproj).toAdditive
        (y • (AlgebraicK1.map (algebraMap A B)).toAdditive x) =
      (algebraMap A B).finiteProjectiveModulesK0Restrict hfin' hproj' y • x := by
  obtain ⟨x, rfl⟩ := (FiniteProjectiveRight.bassK1Equiv A).surjective x
  rw [← FiniteProjectiveRight.bassK1Equiv_bassK1Map, ← FiniteProjectiveRight.bassK1Equiv_smul,
    ← FiniteProjectiveRight.bassK1Equiv_smul]
  refine ((algebraMap A B).bassK1Equiv_bassK1Map_restrictScalars hfin hproj _).symm.trans
    (congrArg _ ?_)
  induction y using SplitK0.induction_on with
  | zero =>
    rw [map_zero]
    -- `rw [zero_smul]` fails to unify the zero of this `K₀` with that of the instance it infers.
    have h₁ := zero_smul (SplitK0.{u} (finiteProjectiveModules B).FullSubcategory)
      (BassK1.map (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars x)
    have h₂ := zero_smul (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) x
    rw [h₁, h₂, map_zero]
  | of Q =>
    rw [finiteProjectiveModulesK0Restrict_of, BassK1.of_smul, BassK1.of_smul,
      ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← BassK1.map_comp, ← BassK1.map_comp,
      BassK1.map_congr _ (FiniteProjectiveModules.extendScalarsCompActionLeftCompRestrictScalarsIso
        A B hfin' hproj' hfin hproj Q)]
  | add y z hy hz => rw [add_smul, map_add, hy, hz, map_add, add_smul]
  | neg y hy => rw [neg_smul, map_neg, hy, map_neg, neg_smul]

end ProjectionComm

end RingHom
