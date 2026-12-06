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
`TrivSqZeroExt.mapRingHom f` is the induced ring homomorphism
`TrivSqZeroExt R M →+* TrivSqZeroExt S N` sending `(r, m) ↦ (a r, f m)`.

## Main definitions and results

* `TrivSqZeroExt.mapRingHom`, `TrivSqZeroExt.fst_mapRingHom`,
  `TrivSqZeroExt.snd_mapRingHom`, `TrivSqZeroExt.mapRingHom_inl`,
  `TrivSqZeroExt.mapRingHom_inr`, `TrivSqZeroExt.mapRingHom_id`,
  `TrivSqZeroExt.mapRingHom_comp`, `TrivSqZeroExt.mapRingHom_eq_toRingHom_map`:
  the induced ring homomorphism, functoriality, and agreement with `TrivSqZeroExt.map`.
* `TrivSqZeroExt.mapRingHom_injective_iff`,
  `TrivSqZeroExt.mapRingHom_surjective_iff`,
  `TrivSqZeroExt.mapRingHom_bijective_iff`: injectivity, surjectivity, and bijectivity
  criteria in terms of `a` and `f`.
* `TrivSqZeroExt.mapRingEquiv`, `TrivSqZeroExt.coe_mapRingEquiv`,
  `TrivSqZeroExt.toRingHom_mapRingEquiv`, `TrivSqZeroExt.mapRingEquiv_symm`,
  `TrivSqZeroExt.mapRingEquiv_refl`, `TrivSqZeroExt.mapRingEquiv_trans`,
  `TrivSqZeroExt.mapRingEquiv_eq_toRingEquiv_trivSqZeroExtCongr`: the induced ring equivalence, its
  coercion/inverse/functoriality laws, and agreement with `LinearEquiv.trivSqZeroExtCongr`.
* `TrivSqZeroExt.mapAlgHom`, `TrivSqZeroExt.coe_mapAlgHom`,
  `TrivSqZeroExt.toRingHom_mapAlgHom`, `TrivSqZeroExt.mapAlgHom_id`,
  `TrivSqZeroExt.mapAlgHom_comp`, `TrivSqZeroExt.fstHom_comp_mapAlgHom`:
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
def mapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) : tsze R M →+* tsze S N where
  toFun x := inl (a x.fst) + inr (f x.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) <| by
    simp [snd_mul, op_smul_eq_smul, map_add, LinearMap.map_smulₛₗ]
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem fst_mapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (mapRingHom f x).fst = a x.fst := by simp [mapRingHom]

@[simp] theorem snd_mapRingHom {a : R →+* S} (f : M →ₛₗ[a] N) (x : tsze R M) :
    (mapRingHom f x).snd = f x.snd := by simp [mapRingHom]

@[simp] theorem mapRingHom_inl {a : R →+* S} (f : M →ₛₗ[a] N) (r : R) :
    mapRingHom f (inl r) = inl (a r) := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem mapRingHom_inr {a : R →+* S} (f : M →ₛₗ[a] N) (m : M) :
    mapRingHom f (inr m) = inr (f m) := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem mapRingHom_id :
    mapRingHom (LinearMap.id : M →ₗ[R] M) = RingHom.id (tsze R M) :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem mapRingHom_comp {a : R →+* S} {b : S →+* T} {c : R →+* T}
    [RingHomCompTriple a b c] (g : N →ₛₗ[b] P) (f : M →ₛₗ[a] N) :
    mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f) :=
  RingHom.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem mapRingHom_eq_toRingHom_map {R' : Type u₁} {M' : Type v₁} {N' : Type v₂} [CommSemiring R']
    [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (f : M' →ₗ[R'] N') : mapRingHom f = (TrivSqZeroExt.map f).toRingHom :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

/-- The induced ring homomorphism `mapRingHom f : R ⊕ M →+* S ⊕ N` is injective if and only if
both `a` and `f` are injective. -/
theorem mapRingHom_injective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Injective (mapRingHom f) ↔ Function.Injective a ∧ Function.Injective f :=
  ⟨fun h ↦ ⟨fun _ _ hr ↦ inl_injective (h (by simp [hr])),
    fun _ _ hm ↦ inr_injective (h (by simp [hm]))⟩, fun ⟨ha, hf⟩ _ _ hxy ↦
    TrivSqZeroExt.ext (ha (by simpa using congrArg fst hxy))
      (hf (by simpa using congrArg snd hxy))⟩

/-- The induced ring homomorphism `mapRingHom f : R ⊕ M →+* S ⊕ N` is surjective if and only if
both `a` and `f` are surjective. -/
theorem mapRingHom_surjective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Surjective (mapRingHom f) ↔ Function.Surjective a ∧ Function.Surjective f := by
  refine ⟨fun h ↦ ⟨fun s ↦ ?_, fun n ↦ ?_⟩, fun ⟨ha, hf⟩ y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (inl s); exact ⟨x.fst, by simpa using congrArg fst hx⟩
  · obtain ⟨x, hx⟩ := h (inr n); exact ⟨x.snd, by simpa using congrArg snd hx⟩
  · obtain ⟨r, hr⟩ := ha y.fst; obtain ⟨m, hm⟩ := hf y.snd
    exact ⟨inl r + inr m, TrivSqZeroExt.ext (by simp [hr]) (by simp [hm])⟩

/-- The induced ring homomorphism `mapRingHom f : R ⊕ M →+* S ⊕ N` is bijective if and only if
both `a` and `f` are bijective. -/
theorem mapRingHom_bijective_iff {a : R →+* S} (f : M →ₛₗ[a] N) :
    Function.Bijective (mapRingHom f) ↔ Function.Bijective a ∧ Function.Bijective f := by
  simp only [Function.Bijective, mapRingHom_injective_iff, mapRingHom_surjective_iff]; tauto

/-- A semilinear equivalence `f : M ≃ₛₗ[a] N` over an inverse pair of ring homomorphisms `a`, `a'`
between symmetric bimodules induces a ring equivalence `R ⊕ M ≃+* S ⊕ N`. -/
def mapRingEquiv {a : R →+* S} {a' : S →+* R} [RingHomInvPair a a'] [RingHomInvPair a' a]
    (f : M ≃ₛₗ[a] N) : tsze R M ≃+* tsze S N :=
  { mapRingHom f.toLinearMap with
    invFun := mapRingHom f.symm.toLinearMap
    left_inv _ := TrivSqZeroExt.ext (by simp) (by simp)
    right_inv _ := TrivSqZeroExt.ext (by simp) (by simp) }

@[simp] theorem coe_mapRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    ⇑(mapRingEquiv f) = mapRingHom f.toLinearMap := by rfl

@[simp] theorem toRingHom_mapRingEquiv {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    (mapRingEquiv f : tsze R M →+* tsze S N) = mapRingHom f.toLinearMap := by rfl

@[simp] theorem mapRingEquiv_symm {a : R →+* S} {a' : S →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a] (f : M ≃ₛₗ[a] N) :
    (mapRingEquiv f).symm = mapRingEquiv f.symm := by rfl

@[simp] theorem mapRingEquiv_refl :
    mapRingEquiv (LinearEquiv.refl R M) = RingEquiv.refl (tsze R M) :=
  RingEquiv.ext fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem mapRingEquiv_trans {a : R →+* S} {a' : S →+* R}
    {b : S →+* T} {b' : T →+* S} {c : R →+* T} {c' : T →+* R}
    [RingHomInvPair a a'] [RingHomInvPair a' a]
    [RingHomInvPair b b'] [RingHomInvPair b' b]
    [RingHomInvPair c c'] [RingHomInvPair c' c]
    [RingHomCompTriple a b c] [RingHomCompTriple b' a' c']
    (f : M ≃ₛₗ[a] N) (g : N ≃ₛₗ[b] P) :
    mapRingEquiv (f.trans g) = (mapRingEquiv f).trans (mapRingEquiv g) :=
  RingEquiv.ext fun _ ↦
    TrivSqZeroExt.ext (by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b)]) (by simp)

theorem mapRingEquiv_eq_toRingEquiv_trivSqZeroExtCongr {R' : Type u₁} {M' : Type v₁} {N' : Type v₂}
    [CommSemiring R'] [AddCommMonoid M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
    [AddCommMonoid N'] [Module R' N'] [Module R'ᵐᵒᵖ N'] [IsCentralScalar R' N']
    (e : M' ≃ₗ[R'] N') : mapRingEquiv e = e.trivSqZeroExtCongr.toRingEquiv :=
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
def mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) : tsze A M →ₐ[k] tsze B N :=
  { mapRingHom f with
    commutes' r := by
      rw [algebraMap_eq_inl', algebraMap_eq_inl']
      exact (mapRingHom_inl f _).trans (congrArg inl (a.commutes r)) }

@[simp] theorem coe_mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    ⇑(mapAlgHom a f) = mapRingHom f := by rfl

@[simp] theorem toRingHom_mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (mapAlgHom a f : tsze A M →+* tsze B N) = mapRingHom f := by rfl

@[simp] theorem fst_mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) (x : tsze A M) :
    (mapAlgHom a f x).fst = a x.fst := by
  rw [coe_mapAlgHom, fst_mapRingHom]; rfl

@[simp] theorem snd_mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) (x : tsze A M) :
    (mapAlgHom a f x).snd = f x.snd := by
  rw [coe_mapAlgHom, snd_mapRingHom]

@[simp] theorem mapAlgHom_id :
    mapAlgHom (AlgHom.id k A) (LinearMap.id : M →ₗ[A] M) = AlgHom.id k (tsze A M) :=
  AlgHom.toRingHom_injective mapRingHom_id

@[simp] theorem mapAlgHom_comp (a : A →ₐ[k] B) (b : B →ₐ[k] C)
    (g : N →ₛₗ[b.toRingHom] P) (f : M →ₛₗ[a.toRingHom] N) :
    mapAlgHom (b.comp a) (g.comp f) = (mapAlgHom b g).comp (mapAlgHom a f) :=
  AlgHom.toRingHom_injective <| by
    rw [toRingHom_mapAlgHom, AlgHom.comp_toRingHom, toRingHom_mapAlgHom, toRingHom_mapAlgHom]
    exact mapRingHom_comp g f

@[simp] theorem fstHom_comp_mapAlgHom (a : A →ₐ[k] B) (f : M →ₛₗ[a.toRingHom] N) :
    (TrivSqZeroExt.fstHom k B N).comp (mapAlgHom a f) =
      a.comp (TrivSqZeroExt.fstHom k A M) :=
  AlgHom.ext fun x ↦ fst_mapAlgHom a f x

end AlgHom

end TrivSqZeroExt
