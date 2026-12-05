/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.TrivSqZeroExt.MapEquiv

/-!
# Semilinear functoriality of trivial square-zero extensions

Mathlib's `TrivSqZeroExt.map` applies an `R`-linear map `f : M →ₗ[R] N` on the square-zero part
while keeping the base ring `R` fixed, and `LinearEquiv.trivSqZeroExtCongr` in
`TauCeti.Algebra.TrivSqZeroExt.MapEquiv` packages the case of a linear equivalence. This file
extends functoriality to morphisms that also vary the base ring or algebra: given `a : R →+* S`
and an `a`-semilinear map `f : M →ₛₗ[a] N` between symmetric bimodules,
`TrivSqZeroExt.semilinearMap f` is the induced ring homomorphism
`TrivSqZeroExt R M →+* TrivSqZeroExt S N` sending `(r, m) ↦ (a r, f m)`.

## Main definitions and results

* `TrivSqZeroExt.semilinearMap`, `TrivSqZeroExt.fst_semilinearMap`,
  `TrivSqZeroExt.snd_semilinearMap`, `TrivSqZeroExt.semilinearMap_inl`,
  `TrivSqZeroExt.semilinearMap_inr`, `TrivSqZeroExt.semilinearMap_id`,
  `TrivSqZeroExt.semilinearMap_comp`, `TrivSqZeroExt.semilinearMap_linearMap`:
  the induced ring homomorphism, functoriality, and agreement with `TrivSqZeroExt.map`.
* `TrivSqZeroExt.semilinearMap_injective_iff`,
  `TrivSqZeroExt.semilinearMap_surjective_iff`,
  `TrivSqZeroExt.semilinearMap_bijective_iff`: injectivity, surjectivity, and bijectivity
  criteria in terms of `a` and `f`.
* `TrivSqZeroExt.semilinearRingEquiv`, `TrivSqZeroExt.coe_semilinearRingEquiv`,
  `TrivSqZeroExt.toRingHom_semilinearRingEquiv`, `TrivSqZeroExt.semilinearRingEquiv_symm`,
  `TrivSqZeroExt.semilinearRingEquiv_refl`, `TrivSqZeroExt.semilinearRingEquiv_trans`,
  `TrivSqZeroExt.semilinearRingEquiv_linearEquiv`: the induced ring equivalence, its
  coercion/inverse/functoriality laws, and agreement with `LinearEquiv.trivSqZeroExtCongr`.
* `TrivSqZeroExt.semilinearAlgHom`, `TrivSqZeroExt.coe_semilinearAlgHom`,
  `TrivSqZeroExt.toRingHom_semilinearAlgHom`, `TrivSqZeroExt.semilinearAlgHom_id`,
  `TrivSqZeroExt.semilinearAlgHom_comp`, `TrivSqZeroExt.fstHom_comp_semilinearAlgHom`:
  the `k`-algebra homomorphism version.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), synced in `leanprover-community/riemann-hypothesis` at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, file `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.HodgeTest.sqZeroExt`).
-/

public section

@[inherit_doc] local notation "tsze" => TrivSqZeroExt

namespace TrivSqZeroExt

universe u₁ u₂ u₃ v₁ v₂ v₃ w

section RingHom

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} {M : Type v₁} {N : Type v₂} {P : Type v₃}
  [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommMonoid N] [Module S N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N]
  [AddCommMonoid P] [Module T P] [Module Tᵐᵒᵖ P] [IsCentralScalar T P]

/-- For a ring homomorphism `a : R →+* S` and an `a`-semilinear map `f : M →ₛₗ[a] N` between
symmetric bimodules, the induced ring homomorphism `R ⊕ M →+* S ⊕ N` sending
`(r, m) ↦ (a r, f m)`. -/
def semilinearMap {a : R →+* S} (f : M →ₛₗ[a] N) : tsze R M →+* tsze S N where
  toFun x := inl (a x.fst) + inr (f x.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) <| by
    simp [snd_mul, op_smul_eq_smul, map_add, LinearMap.map_smulₛₗ]
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem fst_semilinearMap {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (semilinearMap f x).fst = a x.fst := by simp [semilinearMap]

@[simp] theorem snd_semilinearMap {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (semilinearMap f x).snd = f x.snd := by simp [semilinearMap]

@[simp] theorem semilinearMap_inl {a : R →+* S} (f : M →ₛₗ[a] N) (r : R) :
    semilinearMap f (inl r) = inl (a r) := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem semilinearMap_inr {a : R →+* S} (f : M →ₛₗ[a] N) (m : M) :
    semilinearMap f (inr m) = inr (f m) := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem semilinearMap_id :
    semilinearMap (LinearMap.id : M →ₗ[R] M) = RingHom.id (tsze R M) :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem semilinearMap_comp {a : R →+* S} {b : S →+* T} {c : R →+* T}
    [RingHomCompTriple a b c] (g : N →ₛₗ[b] P) (f : M →ₛₗ[a] N) :
    semilinearMap (g.comp f) = (semilinearMap g).comp (semilinearMap f) :=
  RingHom.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem semilinearMap_linearMap {R' : Type u₁} {M' : Type v₁} {N' : Type v₂} [CommSemiring R']
    [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (f : M' →ₗ[R'] N') : semilinearMap f = (TrivSqZeroExt.map f).toRingHom :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

/-- The induced ring homomorphism `semilinearMap f : R ⊕ M →+* S ⊕ N` is injective if and only if
both `a` and `f` are injective. -/
theorem semilinearMap_injective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Injective (semilinearMap f) ↔ Function.Injective a ∧ Function.Injective f :=
  ⟨fun h ↦ ⟨fun _ _ hr ↦ inl_injective (h (by simp [hr])),
    fun _ _ hm ↦ inr_injective (h (by simp [hm]))⟩, fun ⟨ha, hf⟩ _ _ hxy ↦
    TrivSqZeroExt.ext (ha (by simpa using congrArg fst hxy))
      (hf (by simpa using congrArg snd hxy))⟩

/-- The induced ring homomorphism `semilinearMap f : R ⊕ M →+* S ⊕ N` is surjective if and only if
both `a` and `f` are surjective. -/
theorem semilinearMap_surjective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Surjective (semilinearMap f) ↔ Function.Surjective a ∧ Function.Surjective f := by
  refine ⟨fun h ↦ ⟨fun s ↦ ?_, fun n ↦ ?_⟩, fun ⟨ha, hf⟩ y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (inl s); exact ⟨x.fst, by simpa using congrArg fst hx⟩
  · obtain ⟨x, hx⟩ := h (inr n); exact ⟨x.snd, by simpa using congrArg snd hx⟩
  · obtain ⟨r, hr⟩ := ha y.fst; obtain ⟨m, hm⟩ := hf y.snd
    exact ⟨inl r + inr m, TrivSqZeroExt.ext (by simp [hr]) (by simp [hm])⟩

/-- The induced ring homomorphism `semilinearMap f : R ⊕ M →+* S ⊕ N` is bijective if and only if
both `a` and `f` are bijective. -/
theorem semilinearMap_bijective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Bijective (semilinearMap f) ↔ Function.Bijective a ∧ Function.Bijective f := by
  simp only [Function.Bijective, semilinearMap_injective_iff, semilinearMap_surjective_iff]; tauto

/-- A semilinear equivalence `f : M ≃ₛₗ[a] N` over an inverse pair of ring homomorphisms `a`, `a'`
between symmetric bimodules induces a ring equivalence `R ⊕ M ≃+* S ⊕ N`. -/
def semilinearRingEquiv {a : R →+* S} {a' : S →+* R} [RingHomInvPair a a'] [RingHomInvPair a' a]
    (f : M ≃ₛₗ[a] N) : tsze R M ≃+* tsze S N :=
  { semilinearMap f.toLinearMap with
    invFun := semilinearMap f.symm.toLinearMap
    left_inv _ := TrivSqZeroExt.ext (by simp) (by simp)
    right_inv _ := TrivSqZeroExt.ext (by simp) (by simp) }

@[simp] theorem coe_semilinearRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    ⇑(semilinearRingEquiv f) = semilinearMap f.toLinearMap := by rfl

@[simp] theorem toRingHom_semilinearRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    (semilinearRingEquiv f : tsze R M →+* tsze S N) = semilinearMap f.toLinearMap := by rfl

@[simp] theorem semilinearRingEquiv_symm {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    (semilinearRingEquiv f).symm = semilinearRingEquiv f.symm := by rfl

@[simp] theorem semilinearRingEquiv_refl :
    semilinearRingEquiv (LinearEquiv.refl R M) = RingEquiv.refl (tsze R M) :=
  RingEquiv.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem semilinearRingEquiv_trans {a : R →+* S} {a' : S →+* R}
    {b : S →+* T} {b' : T →+* S} {c : R →+* T} {c' : T →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a]
    [RingHomInvPair b b'] [RingHomInvPair b' b]
    [RingHomInvPair c c'] [RingHomInvPair c' c]
    [RingHomCompTriple a b c] [RingHomCompTriple b' a' c']
    (f : M ≃ₛₗ[a] N) (g : N ≃ₛₗ[b] P) :
    semilinearRingEquiv (f.trans g) = (semilinearRingEquiv f).trans (semilinearRingEquiv g) :=
  RingEquiv.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem semilinearRingEquiv_linearEquiv {R' : Type u₁} {M' : Type v₁} {N' : Type v₂}
    [CommSemiring R'] [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (e : M' ≃ₗ[R'] N') : semilinearRingEquiv e = e.trivSqZeroExtCongr.toRingEquiv :=
  RingEquiv.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

end RingHom

section AlgHom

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
def semilinearAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) : tsze A M →ₐ[k] tsze B N :=
  { semilinearMap f with
    commutes' r := by
      rw [algebraMap_eq_inl', algebraMap_eq_inl']
      exact (semilinearMap_inl f _).trans (congrArg inl (a.commutes r)) }

@[simp] theorem coe_semilinearAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    ⇑(semilinearAlgHom a f) = semilinearMap f := by rfl

@[simp] theorem toRingHom_semilinearAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (semilinearAlgHom a f : tsze A M →+* tsze B N) = semilinearMap f := by rfl

@[simp] theorem semilinearAlgHom_id :
    semilinearAlgHom (AlgHom.id k A) (LinearMap.id : M →ₗ[A] M) = AlgHom.id k (tsze A M) :=
  AlgHom.ext fun x ↦
    (congrFun (coe_semilinearAlgHom (AlgHom.id k A) (LinearMap.id : M →ₗ[A] M)) x).trans <| by
      simp

@[simp] theorem semilinearAlgHom_comp (a : A →ₐ[k] B) (b : B →ₐ[k] C)
    (g : N →ₛₗ[b.toRingHom] P) (f : M →ₛₗ[a.toRingHom] N) :
    semilinearAlgHom (b.comp a) (g.comp f) = (semilinearAlgHom b g).comp (semilinearAlgHom a f) :=
  AlgHom.ext fun x ↦
    (congrFun (coe_semilinearAlgHom (b.comp a) (g.comp f)) x).trans <| by
      rw [AlgHom.comp_apply, coe_semilinearAlgHom, coe_semilinearAlgHom]
      exact TrivSqZeroExt.ext
        (by rw [fst_semilinearMap, fst_semilinearMap, fst_semilinearMap]; rfl)
        (by rw [snd_semilinearMap, snd_semilinearMap, snd_semilinearMap]; rfl)

@[simp] theorem fstHom_comp_semilinearAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (TrivSqZeroExt.fstHom k B N).comp (semilinearAlgHom a f) =
      a.comp (TrivSqZeroExt.fstHom k A M) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_semilinearAlgHom, fstHom_apply, fstHom_apply,
      fst_semilinearMap]
    rfl

end AlgHom

end TrivSqZeroExt
