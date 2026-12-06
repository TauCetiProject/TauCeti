/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.MapEquiv

/-!
# Semilinear functoriality of trivial square-zero extensions

Mathlib's `TrivSqZeroExt.map` applies an `R`-linear map `f : M →ₗ[R] N` on the square-zero part
while keeping the base ring `R` fixed, and `LinearEquiv.trivSqZeroExtCongr` in
`TauCeti.Algebra.TrivSqZeroExt.MapEquiv` packages the case of a linear equivalence. This file
extends functoriality to morphisms that also vary the base ring or algebra: given `a : R →+* S`
and an `a`-semilinear map `f : M →ₛₗ[a] N` between symmetric bimodules,
`LinearMap.trivSqZeroExtMapRingHom f` is the induced ring homomorphism
`TrivSqZeroExt R M →+* TrivSqZeroExt S N` sending `(r, m) ↦ (a r, f m)`.

## Main definitions and results

* `LinearMap.trivSqZeroExtMapRingHom`, `LinearMap.fst_trivSqZeroExtMapRingHom`,
  `LinearMap.snd_trivSqZeroExtMapRingHom`, `LinearMap.trivSqZeroExtMapRingHom_inl`,
  `LinearMap.trivSqZeroExtMapRingHom_inr`, `LinearMap.trivSqZeroExtMapRingHom_id`,
  `LinearMap.trivSqZeroExtMapRingHom_comp`,
  `LinearMap.trivSqZeroExtMapRingHom_eq_toRingHom_map`: the induced ring homomorphism,
  functoriality, and agreement with `TrivSqZeroExt.map`.
* `LinearMap.trivSqZeroExtMapRingHom_injective_iff`,
  `LinearMap.trivSqZeroExtMapRingHom_surjective_iff`,
  `LinearMap.trivSqZeroExtMapRingHom_bijective_iff`: injectivity, surjectivity, and bijectivity
  criteria in terms of `a` and `f`.
* `LinearEquiv.trivSqZeroExtMapRingEquiv`, `LinearEquiv.coe_trivSqZeroExtMapRingEquiv`,
  `LinearEquiv.toRingHom_trivSqZeroExtMapRingEquiv`, `LinearEquiv.trivSqZeroExtMapRingEquiv_symm`,
  `LinearEquiv.trivSqZeroExtMapRingEquiv_refl`, `LinearEquiv.trivSqZeroExtMapRingEquiv_trans`,
  `LinearEquiv.trivSqZeroExtMapRingEquiv_eq_toRingEquiv_trivSqZeroExtCongr`: the induced ring
  equivalence, its coercion/inverse/functoriality laws, and agreement with
  `LinearEquiv.trivSqZeroExtCongr`.
* `AlgHom.trivSqZeroExtMapAlgHom`, `AlgHom.coe_trivSqZeroExtMapAlgHom`,
  `AlgHom.toRingHom_trivSqZeroExtMapAlgHom`, `AlgHom.fst_trivSqZeroExtMapAlgHom`,
  `AlgHom.snd_trivSqZeroExtMapAlgHom`, `AlgHom.trivSqZeroExtMapAlgHom_id`,
  `AlgHom.trivSqZeroExtMapAlgHom_comp`, `AlgHom.fstHom_comp_trivSqZeroExtMapAlgHom`:
  the `k`-algebra homomorphism version.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), synced in `leanprover-community/riemann-hypothesis` at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, file `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.HodgeTest.sqZeroExt`).
-/

public section

@[inherit_doc] local notation "tsze" => TrivSqZeroExt

open TrivSqZeroExt

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace LinearMap

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} {M : Type v₁} {N : Type v₂} {P : Type v₃}
  [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommMonoid N] [Module S N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N]
  [AddCommMonoid P] [Module T P] [Module Tᵐᵒᵖ P] [IsCentralScalar T P]

/-- For a ring homomorphism `a : R →+* S` and an `a`-semilinear map `f : M →ₛₗ[a] N` between
symmetric bimodules, the induced ring homomorphism `R ⊕ M →+* S ⊕ N` sending
`(r, m) ↦ (a r, f m)`. -/
def trivSqZeroExtMapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) : tsze R M →+* tsze S N where
  toFun x := TrivSqZeroExt.inl (a x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) <| by
    simp [snd_mul, op_smul_eq_smul, map_add, LinearMap.map_smulₛₗ]
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem fst_trivSqZeroExtMapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (f.trivSqZeroExtMapRingHom x).fst = a x.fst := by simp [trivSqZeroExtMapRingHom]

@[simp] theorem snd_trivSqZeroExtMapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (f.trivSqZeroExtMapRingHom x).snd = f x.snd := by simp [trivSqZeroExtMapRingHom]

@[simp] theorem trivSqZeroExtMapRingHom_inl {a : R →+* S} (f : M →ₛₗ[a] N) (r : R) :
    f.trivSqZeroExtMapRingHom (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (a r) :=
  TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem trivSqZeroExtMapRingHom_inr {a : R →+* S} (f : M →ₛₗ[a] N) (m : M) :
    f.trivSqZeroExtMapRingHom (TrivSqZeroExt.inr m) = TrivSqZeroExt.inr (f m) :=
  TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem trivSqZeroExtMapRingHom_id :
    (LinearMap.id : M →ₗ[R] M).trivSqZeroExtMapRingHom = RingHom.id (tsze R M) :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem trivSqZeroExtMapRingHom_comp {a : R →+* S} {b : S →+* T} {c : R →+* T}
    [RingHomCompTriple a b c] (g : N →ₛₗ[b] P) (f : M →ₛₗ[a] N) :
    (g.comp f).trivSqZeroExtMapRingHom =
      g.trivSqZeroExtMapRingHom.comp f.trivSqZeroExtMapRingHom :=
  RingHom.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem trivSqZeroExtMapRingHom_eq_toRingHom_map {R' : Type u₁} {M' : Type v₁} {N' : Type v₂}
    [CommSemiring R'] [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (f : M' →ₗ[R'] N') : f.trivSqZeroExtMapRingHom = (TrivSqZeroExt.map f).toRingHom :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

/-- As a bare function `R × M → S × N`, `f.trivSqZeroExtMapRingHom` is `Prod.map a f`. -/
theorem coe_trivSqZeroExtMapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) :
    (⇑f.trivSqZeroExtMapRingHom : R × M → S × N) = Prod.map a f :=
  funext fun x ↦ Prod.ext (fst_trivSqZeroExtMapRingHom f x) (snd_trivSqZeroExtMapRingHom f x)

/-- The induced ring homomorphism `f.trivSqZeroExtMapRingHom : R ⊕ M →+* S ⊕ N` is injective if
and only if both `a` and `f` are injective. -/
@[simp]
theorem trivSqZeroExtMapRingHom_injective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Injective f.trivSqZeroExtMapRingHom ↔ Function.Injective a ∧ Function.Injective f := by
  rw [coe_trivSqZeroExtMapRingHom]
  exact Prod.map_injective

/-- The induced ring homomorphism `f.trivSqZeroExtMapRingHom : R ⊕ M →+* S ⊕ N` is surjective if
and only if both `a` and `f` are surjective. -/
@[simp]
theorem trivSqZeroExtMapRingHom_surjective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Surjective f.trivSqZeroExtMapRingHom ↔
      Function.Surjective a ∧ Function.Surjective f := by
  rw [coe_trivSqZeroExtMapRingHom]
  exact Prod.map_surjective

/-- The induced ring homomorphism `f.trivSqZeroExtMapRingHom : R ⊕ M →+* S ⊕ N` is bijective if
and only if both `a` and `f` are bijective. -/
@[simp]
theorem trivSqZeroExtMapRingHom_bijective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Bijective f.trivSqZeroExtMapRingHom ↔ Function.Bijective a ∧ Function.Bijective f := by
  rw [coe_trivSqZeroExtMapRingHom]
  exact Prod.map_bijective

end LinearMap

namespace LinearEquiv

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} {M : Type v₁} {N : Type v₂} {P : Type v₃}
  [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommMonoid N] [Module S N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N]
  [AddCommMonoid P] [Module T P] [Module Tᵐᵒᵖ P] [IsCentralScalar T P]

/-- A semilinear equivalence `f : M ≃ₛₗ[a] N` over an inverse pair of ring homomorphisms `a`, `a'`
between symmetric bimodules induces a ring equivalence `R ⊕ M ≃+* S ⊕ N`. -/
def trivSqZeroExtMapRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) : tsze R M ≃+* tsze S N :=
  { f.toLinearMap.trivSqZeroExtMapRingHom with
    invFun := f.symm.toLinearMap.trivSqZeroExtMapRingHom
    left_inv _ := TrivSqZeroExt.ext (by simp) (by simp)
    right_inv _ := TrivSqZeroExt.ext (by simp) (by simp) }

@[simp] theorem coe_trivSqZeroExtMapRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    ⇑f.trivSqZeroExtMapRingEquiv = f.toLinearMap.trivSqZeroExtMapRingHom := by rfl

@[simp] theorem toRingHom_trivSqZeroExtMapRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    (f.trivSqZeroExtMapRingEquiv : tsze R M →+* tsze S N) =
      f.toLinearMap.trivSqZeroExtMapRingHom := by rfl

@[simp] theorem trivSqZeroExtMapRingEquiv_symm {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    f.trivSqZeroExtMapRingEquiv.symm = f.symm.trivSqZeroExtMapRingEquiv :=
  -- `RingEquiv.symm` swaps `toFun`/`invFun`, which are definitionally `f.trivSqZeroExtMapRingHom`
  -- and `f.symm.trivSqZeroExtMapRingHom`, matching `f.symm.trivSqZeroExtMapRingEquiv` via
  -- `LinearEquiv.symm_symm`.
  by rfl

@[simp] theorem trivSqZeroExtMapRingEquiv_refl :
    (LinearEquiv.refl R M).trivSqZeroExtMapRingEquiv = RingEquiv.refl (tsze R M) :=
  RingEquiv.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem trivSqZeroExtMapRingEquiv_trans {a : R →+* S} {a' : S →+* R}
    {b : S →+* T} {b' : T →+* S} {c : R →+* T} {c' : T →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a]
    [RingHomInvPair b b'] [RingHomInvPair b' b]
    [RingHomInvPair c c'] [RingHomInvPair c' c]
    [RingHomCompTriple a b c] [RingHomCompTriple b' a' c']
    (f : M ≃ₛₗ[a] N) (g : N ≃ₛₗ[b] P) :
    (f.trans g).trivSqZeroExtMapRingEquiv =
      f.trivSqZeroExtMapRingEquiv.trans g.trivSqZeroExtMapRingEquiv :=
  RingEquiv.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem trivSqZeroExtMapRingEquiv_eq_toRingEquiv_trivSqZeroExtCongr
    {R' : Type u₁} {M' : Type v₁} {N' : Type v₂}
    [CommSemiring R'] [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (e : M' ≃ₗ[R'] N') : e.trivSqZeroExtMapRingEquiv = e.trivSqZeroExtCongr.toRingEquiv :=
  RingEquiv.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

end LinearEquiv

namespace AlgHom

variable {k : Type w} {A : Type u₁} {B : Type u₂} {C : Type u₃}
  {M : Type v₁} {N : Type v₂} {P : Type v₃} [CommSemiring k] [Semiring A] [Semiring B] [Semiring C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [AddCommMonoid M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsCentralScalar A M]
  [Module k M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommMonoid N] [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [IsCentralScalar B N]
  [Module k N] [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  [AddCommMonoid P] [Module C P] [Module Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P] [IsCentralScalar C P]
  [Module k P] [IsScalarTower k C P] [IsScalarTower k Cᵐᵒᵖ P]

/-- For a `k`-algebra homomorphism `a : A →ₐ[k] B` and an `a`-semilinear map
`f : M →ₛₗ[a.toRingHom] N`, the induced `k`-algebra homomorphism
`TrivSqZeroExt A M →ₐ[k] TrivSqZeroExt B N`. -/
def trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    tsze A M →ₐ[k] tsze B N :=
  { f.trivSqZeroExtMapRingHom with
    commutes' r := by
      rw [algebraMap_eq_inl', algebraMap_eq_inl']
      exact (f.trivSqZeroExtMapRingHom_inl _).trans (congrArg inl (a.commutes r)) }

@[simp] theorem coe_trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    ⇑(a.trivSqZeroExtMapAlgHom f) = f.trivSqZeroExtMapRingHom := by rfl

@[simp] theorem toRingHom_trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (a.trivSqZeroExtMapAlgHom f : tsze A M →+* tsze B N) = f.trivSqZeroExtMapRingHom := by rfl

@[simp] theorem fst_trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N)
    (x : tsze A M) : (a.trivSqZeroExtMapAlgHom f x).fst = a x.fst := by
  simpa [coe_trivSqZeroExtMapAlgHom] using f.fst_trivSqZeroExtMapRingHom x

@[simp] theorem snd_trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N)
    (x : tsze A M) : (a.trivSqZeroExtMapAlgHom f x).snd = f x.snd := by
  rw [coe_trivSqZeroExtMapAlgHom, LinearMap.snd_trivSqZeroExtMapRingHom]

/-- Evaluating `trivSqZeroExtMapAlgHom` on `x` gives `inl (a x.fst) + inr (f x.snd)`. -/
theorem trivSqZeroExtMapAlgHom_apply (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N)
    (x : tsze A M) : a.trivSqZeroExtMapAlgHom f x = inl (a x.fst) + inr (f x.snd) :=
  TrivSqZeroExt.ext
    (by rw [fst_trivSqZeroExtMapAlgHom]; simp)
    (by rw [snd_trivSqZeroExtMapAlgHom]; simp)

@[simp] theorem trivSqZeroExtMapAlgHom_id :
    (AlgHom.id k A).trivSqZeroExtMapAlgHom (LinearMap.id : M →ₗ[A] M) =
      AlgHom.id k (tsze A M) :=
  AlgHom.toRingHom_injective LinearMap.trivSqZeroExtMapRingHom_id

@[simp] theorem trivSqZeroExtMapAlgHom_comp (a : A →ₐ[k] B) (b : B →ₐ[k] C)
    (g : N →ₛₗ[b.toRingHom] P) (f : M →ₛₗ[a.toRingHom] N) :
    (b.comp a).trivSqZeroExtMapAlgHom (g.comp f) =
      (b.trivSqZeroExtMapAlgHom g).comp (a.trivSqZeroExtMapAlgHom f) :=
  AlgHom.toRingHom_injective <| by
    rw [toRingHom_trivSqZeroExtMapAlgHom]
    simpa [AlgHom.comp_toRingHom] using LinearMap.trivSqZeroExtMapRingHom_comp g f

@[simp] theorem fstHom_comp_trivSqZeroExtMapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (TrivSqZeroExt.fstHom k B N).comp (a.trivSqZeroExtMapAlgHom f) =
      a.comp (TrivSqZeroExt.fstHom k A M) :=
  AlgHom.ext fun x ↦ fst_trivSqZeroExtMapAlgHom a f x

@[simp] theorem trivSqZeroExtMapAlgHom_comp_inlAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (a.trivSqZeroExtMapAlgHom f).comp (TrivSqZeroExt.inlAlgHom k A M) =
      (TrivSqZeroExt.inlAlgHom k B N).comp a :=
  AlgHom.ext fun x ↦ f.trivSqZeroExtMapRingHom_inl x

end AlgHom
