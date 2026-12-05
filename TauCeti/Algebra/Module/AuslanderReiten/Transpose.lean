/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic
public import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The Auslander--Reiten transpose

Given a projective presentation `P₁ → P₀ → M`, applying `Hom_A(-, A)` reverses the first map.
The cokernel

`Hom_A(P₁, A) / range(Hom_A(P₀, A) → Hom_A(P₁, A))`

is the **Auslander--Reiten transpose** of the presentation.  It is naturally a left module over the
opposite ring `Aᵐᵒᵖ`: an element `op a` acts on a functional by multiplication by `a` on the right.
Mathlib already supplies this opposite-ring module structure on `Module.Dual A P` and the
precomposition map as `p.lcomp Aᵐᵒᵖ A`; this file forms its cokernel rather than rebuilding either.

The transpose is independent, up to linear equivalence, of the chosen minimal projective
presentation.  More precisely, an isomorphism of presentation diagrams induces an equivalence of
the two cokernels (`AuslanderReitenTranspose.linearEquiv`), characterized on representatives, and
the uniqueness theorem for minimal presentations then gives
`IsMinimalProjectivePresentation.nonempty_linearEquiv_auslanderReitenTranspose`.

The construction is additive in the presenting arrow: `AuslanderReitenTranspose.prodMapEquiv`
identifies the transpose of a direct sum with the product of the two transposes, while
`AuslanderReitenTranspose.compFstEquiv` identifies the transpose of an arrow enlarged by a zero
source summand with the product of its transpose and the dual of that summand.

Vanishing of the transpose forces the presented module to be projective for any right-exact
projective presentation `P₁ → P₀ → M → 0` with finitely generated `P₁`. For a minimal
presentation the converse holds as well, giving
`IsMinimalProjectivePresentation.subsingleton_auslanderReitenTranspose_iff_projective`.
The converse needs minimality: an extra zero source summand contributes its dual to the
transpose, even when the presented module is projective.

The Auslander--Reiten translate `τ = D Tr` applies the duality `D = Hom_k(-, k)` to this
transpose. The base ring `k` of `A` acts on the transpose through `Aᵐᵒᵖ`; this scalar structure
is supplied here alongside the opposite-ring module structure.

## Main definitions

* `AuslanderReitenTranspose`: the cokernel of the dual of the first map in a projective
  presentation.
* `AuslanderReitenTranspose.lift`: the universal property of that cokernel, descending an
  opposite-linear map that kills the functionals factoring through `p₁`.
* `AuslanderReitenTranspose.linearEquiv`: the equivalence induced by an isomorphism of presentation
  diagrams.
* `AuslanderReitenTranspose.prodMapEquiv`: the transpose of a direct sum of arrows is the direct
  sum of their transposes.
* `AuslanderReitenTranspose.compFstEquiv` and `AuslanderReitenTranspose.fstEquiv`: a zero source
  summand contributes its dual to the transpose (and the transpose of a coordinate projection is the
  dual of the discarded summand).

## Main results

* `AuslanderReitenTranspose.subsingleton_iff_exists_comp_eq_id`: for a finitely generated
  projective `P₁`, the transpose of `p₁` vanishes exactly when `p₁` is a split monomorphism.
* `Function.Exact.projective_of_subsingleton_auslanderReitenTranspose`: a right-exact projective
  presentation with finitely generated left-hand source and vanishing transpose presents a
  projective module, without a minimality hypothesis.
* `IsMinimalProjectivePresentation.subsingleton_auslanderReitenTranspose_iff_projective`: for a
  minimal projective presentation with finitely generated left-hand source, **the transpose
  vanishes exactly on the projective modules**. The implication from projectivity is
  `IsMinimalProjectivePresentation.subsingleton_auslanderReitenTranspose_of_projective` and needs
  no finiteness; the implication to projectivity is
  `Function.Exact.projective_of_subsingleton_auslanderReitenTranspose`, and asks
  the left-hand source of the presentation to be finitely generated, which it is over an Artin
  algebra once the presented module is.
* `IsMinimalProjectivePresentation.nonempty_linearEquiv_auslanderReitenTranspose`: the transpose
  does not depend on the chosen minimal presentation.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section IV.1.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Cambridge University Press (2006), Section IV.2.
-/

public section

namespace TauCeti

universe u v w v' w'

variable {A : Type u} [Ring A]

section Transpose

variable {P₀ : Type v} {P₁ : Type w} [AddCommMonoid P₀] [Module A P₀]
  [AddCommMonoid P₁] [Module A P₁]

/-- The **Auslander--Reiten transpose** attached to a projective presentation whose first map is
`p₁ : P₁ → P₀`.  It is the cokernel of the opposite-linear precomposition map
`Hom_A(P₀, A) → Hom_A(P₁, A)`.

Minimality is not needed to form the cokernel.  It is used by
`IsMinimalProjectivePresentation.nonempty_linearEquiv_auslanderReitenTranspose` to show that the
result is independent, up to equivalence, of the chosen presentation of a module. -/
def AuslanderReitenTranspose (p₁ : P₁ →ₗ[A] P₀) : Type _ :=
  Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)

namespace AuslanderReitenTranspose

variable (p₁ : P₁ →ₗ[A] P₀)

instance : AddCommGroup (AuslanderReitenTranspose p₁) :=
  inferInstanceAs (AddCommGroup (Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)))

instance : Module Aᵐᵒᵖ (AuslanderReitenTranspose p₁) :=
  inferInstanceAs (Module Aᵐᵒᵖ (Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)))

section Scalars

variable (k : Type*) [CommSemiring k] [Algebra k A]

/-- A base ring `k` of `A` acts on the transpose, through the algebra map into `Aᵐᵒᵖ`.  This is the
scalar structure the Auslander--Reiten translate dualizes over. -/
instance : Module k (AuslanderReitenTranspose p₁) :=
  inferInstanceAs (Module k (Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)))

instance : IsScalarTower k Aᵐᵒᵖ (AuslanderReitenTranspose p₁) :=
  inferInstanceAs (IsScalarTower k Aᵐᵒᵖ (Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)))

instance : SMulCommClass Aᵐᵒᵖ k (AuslanderReitenTranspose p₁) :=
  inferInstanceAs (SMulCommClass Aᵐᵒᵖ k (Module.Dual A P₁ ⧸ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)))

/-- A scalar of `k`, viewed in `Aᵐᵒᵖ` through the algebra map, acts on the transpose as it does
through the `k`-action itself. -/
@[simp]
theorem op_algebraMap_smul (c : k) (x : AuslanderReitenTranspose p₁) :
    MulOpposite.op (algebraMap k A c) • x = c • x := by
  rw [← MulOpposite.algebraMap_apply, algebraMap_smul]

end Scalars

section ScalarTower

variable {k R : Type*} [CommSemiring k] [CommSemiring R]
  [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]

instance : IsScalarTower k R (AuslanderReitenTranspose p₁) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    rw [← op_algebraMap_smul (k := R), ← op_algebraMap_smul (k := k),
      IsScalarTower.algebraMap_apply k R A]

end ScalarTower

/-- The quotient map from the dual of the first projective onto its Auslander--Reiten transpose. -/
def mk : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose p₁ :=
  (LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)).mkQ

/-- A functional represents zero in the transpose exactly when it factors through the first map of
the presentation. -/
@[simp]
theorem mk_eq_zero_iff (φ : Module.Dual A P₁) :
    mk p₁ φ = 0 ↔ φ ∈ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A) :=
  Submodule.Quotient.mk_eq_zero _

/-- The quotient map onto the transpose kills exactly the functionals factoring through the first
map of the presentation. -/
@[simp]
theorem ker_mk : LinearMap.ker (mk p₁) = LinearMap.range (p₁.lcomp Aᵐᵒᵖ A) := by
  ext φ
  simp [LinearMap.mem_ker]

/-- A functional precomposed with the first map of the presentation vanishes in its cokernel. -/
@[simp]
theorem mk_lcomp (φ : Module.Dual A P₀) :
    mk p₁ (p₁.lcomp Aᵐᵒᵖ A φ) = 0 := by
  rw [mk_eq_zero_iff]
  exact LinearMap.mem_range_self _ φ

/-- Every element of the transpose is represented by a functional on `P₁`. -/
theorem mk_surjective : Function.Surjective (mk p₁) :=
  Submodule.mkQ_surjective _

/-- Two functionals represent the same element of the transpose exactly when their difference
factors through the first map of the presentation. -/
@[simp]
theorem mk_eq_mk_iff (φ ψ : Module.Dual A P₁) :
    mk p₁ φ = mk p₁ ψ ↔ φ - ψ ∈ LinearMap.range (p₁.lcomp Aᵐᵒᵖ A) :=
  Submodule.Quotient.eq _

/-- To prove a property of every element of the transpose it suffices to prove it of the classes
of functionals on `P₁`. -/
@[elab_as_elim]
theorem induction_on {motive : AuslanderReitenTranspose p₁ → Prop}
    (x : AuslanderReitenTranspose p₁) (h : ∀ φ : Module.Dual A P₁, motive (mk p₁ φ)) :
    motive x :=
  Submodule.Quotient.induction_on _ x h

section QuotientEquiv

variable {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]
  {σ : Aᵐᵒᵖ →+* S} {σ' : S →+* Aᵐᵒᵖ}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A semilinear equivalence carrying the range of precomposition onto `Q` identifies the
transpose with the quotient by `Q`. -/
def quotientEquiv (Q : Submodule S N) (e : Module.Dual A P₁ ≃ₛₗ[σ] N)
    (he : (LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)).map e.toLinearMap = Q) :
    AuslanderReitenTranspose p₁ ≃ₛₗ[σ] N ⧸ Q :=
  Submodule.Quotient.equiv _ Q e he

/-- Quotient transport applies the semilinear equivalence to a functional representative. -/
@[simp]
theorem quotientEquiv_mk (Q : Submodule S N) (e : Module.Dual A P₁ ≃ₛₗ[σ] N)
    (he : (LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)).map e.toLinearMap = Q)
    (φ : Module.Dual A P₁) :
    quotientEquiv p₁ Q e he (mk p₁ φ) = Submodule.Quotient.mk (e φ) := by
  -- The transpose, `mk`, and `quotientEquiv` have unexposed bodies. Present their quotient
  -- form locally so that the public quotient application lemmas can apply.
  with_unfolding_all
    change Submodule.Quotient.equiv _ Q e he (Submodule.Quotient.mk φ) = _
    rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- Inverse quotient transport applies the inverse equivalence to a quotient representative. -/
@[simp]
theorem quotientEquiv_symm_mk (Q : Submodule S N) (e : Module.Dual A P₁ ≃ₛₗ[σ] N)
    (he : (LinearMap.range (p₁.lcomp Aᵐᵒᵖ A)).map e.toLinearMap = Q) (n : N) :
    (quotientEquiv p₁ Q e he).symm (Submodule.Quotient.mk n) = mk p₁ (e.symm n) := by
  apply (quotientEquiv p₁ Q e he).injective
  simp

end QuotientEquiv

section DualMap

/-- Over a commutative ring `S`, `p.dualMap` and `(mk p).restrictScalars S` form an exact pair,
identifying `AuslanderReitenTranspose p` with the cokernel of `p.dualMap`. -/
theorem exact_dualMap_mk {S Q₀ Q₁ : Type*} [CommRing S]
    [AddCommMonoid Q₀] [Module S Q₀] [AddCommMonoid Q₁] [Module S Q₁]
    (p : Q₁ →ₗ[S] Q₀) :
    Function.Exact p.dualMap ((mk p).restrictScalars S) := by
  rw [LinearMap.exact_iff, LinearMap.ker_restrictScalars, ker_mk]
  ext φ
  simp [LinearMap.mem_range, LinearMap.dualMap_eq_lcomp, LinearMap.lcomp_apply']

/-- Over a commutative ring `S`, the Auslander--Reiten transpose of `p : Q₁ →ₗ[S] Q₀` is
`S`-linearly equivalent to the cokernel of `p.dualMap`. -/
noncomputable def cokernelDualMapEquiv {S Q₀ Q₁ : Type*} [CommRing S]
    [AddCommMonoid Q₀] [Module S Q₀] [AddCommMonoid Q₁] [Module S Q₁]
    (p : Q₁ →ₗ[S] Q₀) :
    AuslanderReitenTranspose p ≃ₗ[S] Module.Dual S Q₁ ⧸ LinearMap.range p.dualMap :=
  ((exact_dualMap_mk p).linearEquivOfSurjective (mk_surjective p)).symm

/-- `cokernelDualMapEquiv` sends the class of `φ` in the transpose to its class modulo
`LinearMap.range p.dualMap`. -/
@[simp]
theorem cokernelDualMapEquiv_mk {S Q₀ Q₁ : Type*} [CommRing S]
    [AddCommMonoid Q₀] [Module S Q₀] [AddCommMonoid Q₁] [Module S Q₁]
    (p : Q₁ →ₗ[S] Q₀) (φ : Module.Dual S Q₁) :
    cokernelDualMapEquiv p (mk p φ) = Submodule.Quotient.mk φ :=
  (exact_dualMap_mk p).linearEquivOfSurjective_symm_apply (mk_surjective p) φ

/-- The inverse of `cokernelDualMapEquiv` sends the quotient class of `φ` modulo
`LinearMap.range p.dualMap` to `mk p φ`. -/
@[simp]
theorem cokernelDualMapEquiv_symm_mk {S Q₀ Q₁ : Type*} [CommRing S]
    [AddCommMonoid Q₀] [Module S Q₀] [AddCommMonoid Q₁] [Module S Q₁]
    (p : Q₁ →ₗ[S] Q₀) (φ : Module.Dual S Q₁) :
    (cokernelDualMapEquiv p).symm (Submodule.Quotient.mk φ) = mk p φ := by
  apply (cokernelDualMapEquiv p).injective
  simp

end DualMap

section Lift

variable {N : Type*} [AddCommGroup N] [Module Aᵐᵒᵖ N]

/-- The universal property of the transpose: an opposite-linear map out of `Hom_A(P₁, A)` that
kills every functional factoring through `p₁` descends to the cokernel. -/
def lift (f : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] N)
    (hf : ∀ φ : Module.Dual A P₀, f (p₁.lcomp Aᵐᵒᵖ A φ) = 0) :
    AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N :=
  Submodule.liftQ _ f <| by
    rintro _ ⟨φ, rfl⟩
    exact hf φ

@[simp]
theorem lift_mk (f : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] N)
    (hf : ∀ φ : Module.Dual A P₀, f (p₁.lcomp Aᵐᵒᵖ A φ) = 0) (φ : Module.Dual A P₁) :
    lift p₁ f hf (mk p₁ φ) = f φ :=
  Submodule.liftQ_apply _ f φ

/-- `AuslanderReitenTranspose.lift` factors the given map through the quotient map. -/
@[simp]
theorem lift_comp_mk (f : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] N)
    (hf : ∀ φ : Module.Dual A P₀, f (p₁.lcomp Aᵐᵒᵖ A φ) = 0) :
    (lift p₁ f hf).comp (mk p₁) = f :=
  LinearMap.ext fun φ => lift_mk p₁ f hf φ

/-- Opposite-linear maps out of the transpose are determined by their values on representatives. -/
@[ext]
theorem hom_ext {f g : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N}
    (h : ∀ φ : Module.Dual A P₁, f (mk p₁ φ) = g (mk p₁ φ)) : f = g :=
  LinearMap.ext fun x => induction_on p₁ x h

/-- `AuslanderReitenTranspose.lift` is the unique descent of `f` to the transpose. -/
theorem eq_lift (f : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] N)
    (hf : ∀ φ : Module.Dual A P₀, f (p₁.lcomp Aᵐᵒᵖ A φ) = 0)
    (g : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N)
    (hg : ∀ φ : Module.Dual A P₁, g (mk p₁ φ) = f φ) :
    g = lift p₁ f hf :=
  hom_ext p₁ fun φ => by rw [hg, lift_mk]

end Lift

section Additivity

open LinearMap

variable {A₁ A₂ E₁ E₂ : Type*} [AddCommMonoid A₁] [Module A A₁] [AddCommMonoid A₂] [Module A A₂]
  [AddCommMonoid E₁] [Module A E₁] [AddCommMonoid E₂] [Module A E₂]
  (u : A₁ →ₗ[A] E₁) (w : A₂ →ₗ[A] E₂)

/-- **The transpose is additive.** The transpose of the direct sum `u ⊕ w` of two arrows is the
direct sum of their transposes. On representatives it restricts a functional on `A₁ × A₂` to the
two summands. -/
def prodMapEquiv :
    AuslanderReitenTranspose (u.prodMap w) ≃ₗ[Aᵐᵒᵖ]
      AuslanderReitenTranspose u × AuslanderReitenTranspose w :=
  LinearEquiv.ofLinearMap
    (lift (u.prodMap w)
      ((mk u ∘ₗ (inl A A₁ A₂).lcomp Aᵐᵒᵖ A).prod (mk w ∘ₗ (inr A A₁ A₂).lcomp Aᵐᵒᵖ A))
      fun φ => by
        refine Prod.ext ((mk_eq_zero_iff _ _).mpr ⟨φ ∘ₗ inl A E₁ E₂, ?_⟩)
          ((mk_eq_zero_iff _ _).mpr ⟨φ ∘ₗ inr A E₁ E₂, ?_⟩) <;> ext <;> simp)
    ((lift u (mk (u.prodMap w) ∘ₗ (fst A A₁ A₂).lcomp Aᵐᵒᵖ A) fun φ =>
        (mk_eq_zero_iff _ _).mpr ⟨φ ∘ₗ fst A E₁ E₂, by ext <;> simp⟩).coprod
      (lift w (mk (u.prodMap w) ∘ₗ (snd A A₁ A₂).lcomp Aᵐᵒᵖ A) fun φ =>
        (mk_eq_zero_iff _ _).mpr ⟨φ ∘ₗ snd A E₁ E₂, by ext <;> simp⟩))
    (by
      apply prod_ext <;> ext φ <;> simp [lcomp_apply', comp_assoc])
    (by
      ext φ
      simp only [comp_apply, lift_mk, coprod_apply, LinearMap.prod_apply, Function.prod,
        lcomp_apply',
        id_apply]
      rw [← map_add]
      congr 1
      ext <;> simp [← Prod.zero_eq_mk])

/-- The equivalence `prodMapEquiv` restricts a representative to the two summands. -/
@[simp]
theorem prodMapEquiv_mk (φ : Module.Dual A (A₁ × A₂)) :
    prodMapEquiv u w (mk (u.prodMap w) φ) =
      (mk u (φ ∘ₗ inl A A₁ A₂), mk w (φ ∘ₗ inr A A₁ A₂)) := by
  simp [prodMapEquiv, lcomp_apply']

/-- The inverse of `prodMapEquiv` combines representatives using the canonical functional on the
product. -/
@[simp]
theorem prodMapEquiv_symm_mk (φ : Module.Dual A A₁) (ψ : Module.Dual A A₂) :
    (prodMapEquiv u w).symm (mk u φ, mk w ψ) = mk (u.prodMap w) (φ.coprod ψ) := by
  apply (prodMapEquiv u w).injective
  simp

variable (C : Type*) [AddCommMonoid C] [Module A C]

/-- **A zero summand contributes its dual.** Enlarging the source of `u : A₁ → E₁` by a summand
`C` on which the arrow vanishes adds `Hom_A(C, A)` to the transpose. On representatives it
restricts a functional on `A₁ × C` to the two summands. -/
def compFstEquiv :
    AuslanderReitenTranspose (u ∘ₗ fst A A₁ C) ≃ₗ[Aᵐᵒᵖ]
      AuslanderReitenTranspose u × Module.Dual A C :=
  LinearEquiv.ofLinearMap
    (lift (u ∘ₗ fst A A₁ C)
      ((mk u ∘ₗ (inl A A₁ C).lcomp Aᵐᵒᵖ A).prod ((inr A A₁ C).lcomp Aᵐᵒᵖ A))
      fun φ => by
        refine Prod.ext ((mk_eq_zero_iff _ _).mpr ⟨φ, ?_⟩) ?_ <;> ext <;> simp)
    ((lift u (mk (u ∘ₗ fst A A₁ C) ∘ₗ (fst A A₁ C).lcomp Aᵐᵒᵖ A) fun φ =>
        (mk_eq_zero_iff _ _).mpr ⟨φ, by ext <;> simp⟩).coprod
      (mk (u ∘ₗ fst A A₁ C) ∘ₗ (snd A A₁ C).lcomp Aᵐᵒᵖ A))
    (by
      apply prod_ext <;> ext φ <;> simp [lcomp_apply', comp_assoc])
    (by
      ext φ
      simp only [comp_apply, lift_mk, coprod_apply, LinearMap.prod_apply, Function.prod,
        lcomp_apply',
        id_apply]
      rw [← map_add]
      congr 1
      ext <;> simp [← Prod.zero_eq_mk])

/-- The equivalence `compFstEquiv` restricts a representative to the two summands. -/
@[simp]
theorem compFstEquiv_mk (φ : Module.Dual A (A₁ × C)) :
    compFstEquiv u C (mk (u ∘ₗ fst A A₁ C) φ) = (mk u (φ ∘ₗ inl A A₁ C), φ ∘ₗ inr A A₁ C) := by
  simp [compFstEquiv, lcomp_apply']

/-- The inverse of `compFstEquiv` combines representatives using the canonical functional on the
product. -/
@[simp]
theorem compFstEquiv_symm_mk (φ : Module.Dual A A₁) (ψ : Module.Dual A C) :
    (compFstEquiv u C).symm (mk u φ, ψ) = mk (u ∘ₗ fst A A₁ C) (φ.coprod ψ) := by
  apply (compFstEquiv u C).injective
  simp

end Additivity

section Split

/-- **A split presenting map has vanishing transpose.**  If `p₁` admits a retraction, its
Auslander--Reiten transpose is a subsingleton.

No finiteness or projectivity is needed for this direction;
`TauCeti.AuslanderReitenTranspose.exists_comp_eq_id_of_subsingleton` is the converse, and it needs
both. -/
theorem subsingleton_of_comp_eq_id {r : P₀ →ₗ[A] P₁} (hr : r ∘ₗ p₁ = LinearMap.id) :
    Subsingleton (AuslanderReitenTranspose p₁) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p₁ x
  rw [mk_eq_zero_iff]
  refine ⟨φ ∘ₗ r, ?_⟩
  ext y
  simpa using LinearMap.congr_fun (congrArg (fun f => φ ∘ₗ f) hr) y

/-- The Auslander--Reiten transpose of the identity map vanishes. -/
instance subsingleton_id :
    Subsingleton (AuslanderReitenTranspose (LinearMap.id : P₁ →ₗ[A] P₁)) :=
  subsingleton_of_comp_eq_id _ (LinearMap.id_comp _)

/-- The Auslander--Reiten transpose of a map out of a subsingleton module vanishes: it is a
quotient of the dual of `P₁`. -/
instance subsingleton_of_subsingleton [Subsingleton P₁] :
    Subsingleton (AuslanderReitenTranspose p₁) :=
  (mk_surjective p₁).subsingleton

/-- The Auslander--Reiten transpose of the identity map is a `Unique` type. -/
instance instUniqueId :
    Unique (AuslanderReitenTranspose (LinearMap.id : P₁ →ₗ[A] P₁)) :=
  uniqueOfSubsingleton 0

/-- **A vanishing transpose splits the presenting map.**  If `P₁` is a finitely generated
projective module and the transpose of `p₁ : P₁ → P₀` vanishes, then `p₁` admits a retraction.

Both hypotheses on `P₁` are needed, and they are needed together: they supply a *finite* dual
basis of `P₁`, and only finitely many functionals may be assembled into a single map `P₀ → P₁`. -/
theorem exists_comp_eq_id_of_subsingleton [Module.Finite A P₁] [Module.Projective A P₁]
    (h : Subsingleton (AuslanderReitenTranspose p₁)) :
    ∃ r : P₀ →ₗ[A] P₁, r ∘ₗ p₁ = LinearMap.id := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A P₁
  have hcoord : ∀ i : Fin n, ∃ ψ : Module.Dual A P₀,
      p₁.lcomp Aᵐᵒᵖ A ψ = (LinearMap.proj i : (Fin n → A) →ₗ[A] A) ∘ₗ g :=
    fun i => LinearMap.mem_range.mp ((mk_eq_zero_iff p₁ _).mp (Subsingleton.elim _ 0))
  choose ψ hψ using hcoord
  refine ⟨f ∘ₗ LinearMap.pi ψ, LinearMap.ext fun x => ?_⟩
  have hx : LinearMap.pi ψ (p₁ x) = g x := by
    funext i
    simpa using LinearMap.congr_fun (hψ i) x
  simpa [hx] using LinearMap.congr_fun hfg x

/-- **The transpose vanishes exactly when the presenting map splits**, for a finitely generated
projective `P₁`. -/
theorem subsingleton_iff_exists_comp_eq_id [Module.Finite A P₁] [Module.Projective A P₁] :
    Subsingleton (AuslanderReitenTranspose p₁) ↔ ∃ r : P₀ →ₗ[A] P₁, r ∘ₗ p₁ = LinearMap.id :=
  ⟨exists_comp_eq_id_of_subsingleton p₁, fun ⟨_, hr⟩ => subsingleton_of_comp_eq_id p₁ hr⟩

end Split

variable {p₁}

section Equivalence

variable {Q₀ : Type v'} {Q₁ : Type w'} [AddCommMonoid Q₀] [Module A Q₀]
  [AddCommMonoid Q₁] [Module A Q₁]

/-- An isomorphism of the first square of two projective presentations induces an equivalence of
their Auslander--Reiten transposes.  On representatives it sends `φ : Hom_A(P₁, A)` to
`φ ∘ e₁⁻¹ : Hom_A(Q₁, A)`.

The equivalence depends only on the two presentation isomorphisms and their commutative square; the
maps from `P₀` and `Q₀` to the presented module do not enter the cokernel. -/
def linearEquiv {q₁ : Q₁ →ₗ[A] Q₀} (e₀ : P₀ ≃ₗ[A] Q₀)
    (e₁ : P₁ ≃ₗ[A] Q₁)
    (hsquare : e₀.toLinearMap ∘ₗ p₁ = q₁ ∘ₗ e₁.toLinearMap) :
    AuslanderReitenTranspose p₁ ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose q₁ :=
  quotientEquiv p₁ _ (e₁.congrLeft A Aᵐᵒᵖ) (e₀.map_range_lcomp e₁ Aᵐᵒᵖ A hsquare)

/-- The presentation equivalence on transposes, evaluated on a functional representative. -/
@[simp]
theorem linearEquiv_mk {q₁ : Q₁ →ₗ[A] Q₀} (e₀ : P₀ ≃ₗ[A] Q₀)
    (e₁ : P₁ ≃ₗ[A] Q₁)
    (hsquare : e₀.toLinearMap ∘ₗ p₁ = q₁ ∘ₗ e₁.toLinearMap)
    (φ : Module.Dual A P₁) :
    linearEquiv e₀ e₁ hsquare (mk p₁ φ) =
      mk q₁ (e₁.symm.toLinearMap.lcomp Aᵐᵒᵖ A φ) := by
  have hrep : (e₁.congrLeft A Aᵐᵒᵖ : Module.Dual A P₁ →ₗ[Aᵐᵒᵖ] Module.Dual A Q₁) φ =
      e₁.symm.toLinearMap.lcomp Aᵐᵒᵖ A φ := by
    ext x
    simp [LinearMap.lcomp_apply]
  exact (quotientEquiv_mk p₁ _ (e₁.congrLeft A Aᵐᵒᵖ)
    (e₀.map_range_lcomp e₁ Aᵐᵒᵖ A hsquare) φ).trans (congrArg (mk q₁) hrep)

/-- Transport along the identity presentation equivalences is the identity. -/
@[simp]
theorem linearEquiv_refl :
    linearEquiv (LinearEquiv.refl A P₀) (LinearEquiv.refl A P₁) (by simp) =
      LinearEquiv.refl Aᵐᵒᵖ (AuslanderReitenTranspose p₁) := by
  apply LinearEquiv.ext
  intro x
  induction x using induction_on p₁ with
  | _ φ =>
    rw [linearEquiv_mk]
    apply congrArg (mk p₁)
    ext y
    simp only [LinearMap.lcomp_apply, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap,
      LinearMap.id_apply]

/-- Transport along a composite of presentation equivalences is the composite transport. -/
@[simp]
theorem linearEquiv_trans {q₁ : Q₁ →ₗ[A] Q₀}
    {R₀ R₁ : Type*} [AddCommMonoid R₀] [Module A R₀] [AddCommMonoid R₁] [Module A R₁]
    {r₁ : R₁ →ₗ[A] R₀} (e₀ : P₀ ≃ₗ[A] Q₀) (e₁ : P₁ ≃ₗ[A] Q₁)
    (f₀ : Q₀ ≃ₗ[A] R₀) (f₁ : Q₁ ≃ₗ[A] R₁)
    (he : e₀.toLinearMap ∘ₗ p₁ = q₁ ∘ₗ e₁.toLinearMap)
    (hf : f₀.toLinearMap ∘ₗ q₁ = r₁ ∘ₗ f₁.toLinearMap) :
    (linearEquiv e₀ e₁ he).trans (linearEquiv f₀ f₁ hf) =
      linearEquiv (e₀.trans f₀) (e₁.trans f₁)
        (by
          ext x
          have h₀ := LinearMap.congr_fun he x
          have h₁ := LinearMap.congr_fun hf (e₁ x)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h₀ h₁ ⊢
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₀, h₁]) := by
  apply LinearEquiv.ext
  intro x
  induction x using induction_on p₁ with
  | _ φ =>
    rw [LinearEquiv.trans_apply, linearEquiv_mk, linearEquiv_mk, linearEquiv_mk]
    apply congrArg (mk r₁)
    ext y
    simp only [LinearMap.lcomp_apply, LinearEquiv.trans_symm, LinearEquiv.coe_trans,
      LinearMap.comp_apply]

/-- The inverse of transport is transport along the inverse presentation equivalences. -/
@[simp]
theorem linearEquiv_symm {q₁ : Q₁ →ₗ[A] Q₀} (e₀ : P₀ ≃ₗ[A] Q₀)
    (e₁ : P₁ ≃ₗ[A] Q₁)
    (hsquare : e₀.toLinearMap ∘ₗ p₁ = q₁ ∘ₗ e₁.toLinearMap) :
    (linearEquiv e₀ e₁ hsquare).symm =
      linearEquiv e₀.symm e₁.symm
        (by
          ext x
          have h := LinearMap.congr_fun hsquare (e₁.symm x)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply] at h ⊢
          rw [← h, LinearEquiv.symm_apply_apply]) := by
  apply LinearEquiv.ext
  intro x
  induction x using induction_on q₁ with
  | _ φ =>
    apply (linearEquiv e₀ e₁ hsquare).injective
    rw [LinearEquiv.apply_symm_apply, linearEquiv_mk, linearEquiv_mk]
    apply congrArg (mk q₁)
    ext y
    simp only [LinearMap.lcomp_apply, LinearEquiv.symm_symm]
    exact congrArg φ (e₁.apply_symm_apply y).symm

end Equivalence

section Fst

open LinearMap

variable (A₁ C : Type*) [AddCommMonoid A₁] [Module A A₁] [AddCommMonoid C] [Module A C]

/-- **The transpose of a coordinate projection is the dual of the discarded summand.**
A `compFstEquiv`-style identification for `LinearMap.fst A A₁ C`: the transpose
`AuslanderReitenTranspose (LinearMap.fst A A₁ C)` is opposite-linearly equivalent to
`Module.Dual A C`. -/
def fstEquiv :
    AuslanderReitenTranspose (fst A A₁ C) ≃ₗ[Aᵐᵒᵖ] Module.Dual A C :=
  (linearEquiv (q₁ := (LinearMap.id : A₁ →ₗ[A] A₁) ∘ₗ fst A A₁ C)
    (LinearEquiv.refl A A₁) (LinearEquiv.refl A (A₁ × C))
    (LinearMap.ext fun _ ↦ rfl)).trans
    ((compFstEquiv (LinearMap.id : A₁ →ₗ[A] A₁) C).trans LinearEquiv.uniqueProd)

/-- `fstEquiv` restricts a representative functional on `A₁ × C` to the second summand `C`. -/
@[simp]
theorem fstEquiv_mk (φ : Module.Dual A (A₁ × C)) :
    fstEquiv A₁ C (mk (fst A A₁ C) φ) = φ ∘ₗ inr A A₁ C := by
  simp only [fstEquiv, LinearEquiv.trans_apply]
  rw [linearEquiv_mk, compFstEquiv_mk]
  ext x
  simp [lcomp_apply']

/-- The inverse of `fstEquiv` lifts a functional on `C` to `A₁ × C` via `snd`. -/
@[simp]
theorem fstEquiv_symm_apply (ψ : Module.Dual A C) :
    (fstEquiv A₁ C).symm ψ = mk (fst A A₁ C) (ψ ∘ₗ snd A A₁ C) := by
  apply (fstEquiv A₁ C).injective
  ext x
  simp

end Fst

end AuslanderReitenTranspose

end Transpose

section Projectivity

variable {M P₀ P₁ : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀]
  [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
  {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}

/-- A right-exact projective presentation with finitely generated left-hand source and vanishing
Auslander--Reiten transpose presents a projective module. No minimality is required.

Vanishing splits the left-hand arrow, so the presented module is a direct summand of the
middle projective. The converse requires a minimal presentation: an extra zero source summand
contributes its dual to the transpose. -/
theorem _root_.Function.Exact.projective_of_subsingleton_auslanderReitenTranspose
    (h : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hTr : Subsingleton (AuslanderReitenTranspose p₁)) : Module.Projective A M := by
  obtain ⟨r, hr⟩ := AuslanderReitenTranspose.exists_comp_eq_id_of_subsingleton p₁ hTr
  obtain ⟨e, -, -⟩ := h.splitInjectiveEquiv hsurj ⟨r, hr⟩
  let _ : Module.Projective A (P₁ × M) := Module.Projective.of_equiv' e
  exact Module.Projective.of_split (LinearMap.inr A P₁ M) (LinearMap.snd A P₁ M) (by simp)

end Projectivity

namespace IsMinimalProjectivePresentation

variable {M : Type*} [AddCommGroup M] [Module A M]
variable {P₀ : Type v} [AddCommGroup P₀] [Module A P₀]

section Projective

variable {P₁ : Type w} [AddCommMonoid P₁] [Module A P₁]
variable {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}

/-- The Auslander--Reiten transpose of a projective module is zero, represented here by the
stronger typeclass-friendly statement that its underlying quotient is a subsingleton. -/
theorem subsingleton_auslanderReitenTranspose_of_projective
    [Module.Projective A M] (h : IsMinimalProjectivePresentation p₁ p₀) :
    Subsingleton (AuslanderReitenTranspose p₁) := by
  let _ : Subsingleton P₁ := h.subsingleton_of_projective
  infer_instance

end Projective

section Vanishing

variable {P₁ : Type w} [AddCommGroup P₁] [Module A P₁]
variable {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}

/-- **The Auslander--Reiten transpose vanishes exactly on the projective modules.**  This is what
makes `Tr`, and with it the translate `τ = D Tr`, a construction on *non-projective* modules: it
carries no information about a projective one and detects every other. -/
theorem subsingleton_auslanderReitenTranspose_iff_projective [Module.Finite A P₁]
    (h : IsMinimalProjectivePresentation p₁ p₀) :
    Subsingleton (AuslanderReitenTranspose p₁) ↔ Module.Projective A M :=
  ⟨fun hTr => by
      let _ : Module.Projective A P₀ := h.isProjectiveCover.projective
      let _ : Module.Projective A P₁ := h.projective
      exact h.exact.projective_of_subsingleton_auslanderReitenTranspose h.surjective hTr,
    fun _ => h.subsingleton_auslanderReitenTranspose_of_projective⟩

end Vanishing

section Comparison

variable {P₁ : Type w} [AddCommGroup P₁] [Module A P₁]
variable {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}
variable {Q₀ : Type v'} {Q₁ : Type w'} [AddCommGroup Q₀] [Module A Q₀]
  [AddCommGroup Q₁] [Module A Q₁]
variable {q₁ : Q₁ →ₗ[A] Q₀} {q₀ : Q₀ →ₗ[A] M}

/-- The Auslander--Reiten transpose is independent, up to opposite-linear equivalence, of the
chosen minimal projective presentation of a module. -/
theorem nonempty_linearEquiv_auslanderReitenTranspose
    (h : IsMinimalProjectivePresentation p₁ p₀)
    (h' : IsMinimalProjectivePresentation q₁ q₀) :
    Nonempty (AuslanderReitenTranspose p₁ ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose q₁) := by
  obtain ⟨e₀, e₁, -, hsquare⟩ := h.exists_linearEquiv h'
  exact ⟨AuslanderReitenTranspose.linearEquiv e₀ e₁ hsquare⟩

end Comparison

end IsMinimalProjectivePresentation

end TauCeti
