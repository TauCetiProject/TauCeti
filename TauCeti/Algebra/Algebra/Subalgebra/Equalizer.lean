/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import TauCeti.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Algebra.Group.Submonoid.Units
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# Transporting equalizers along isomorphisms, and invariants as an equalizer

Mathlib's `AlgHom.equalizer f g` is the subalgebra of `A` on which two algebra maps
`f g : A →ₐ[R] B` agree. Isomorphisms `eA : A ≃ₐ[R] A'` and `eB : B ≃ₐ[R] B'` transport `f` and
`g` to maps `A' →ₐ[R] B'` (`AlgEquiv.arrowCongr`), and `eA` restricts to an isomorphism between
the two equalizers (`AlgEquiv.equalizerCongr`). This lets an equalizer be computed after replacing
the source and the target by isomorphic models.

The invariant subalgebra `FixedPoints.subalgebra R S G` of a monoid `G` acting on `S` by
`R`-algebra endomorphisms is the equalizer of the diagonal map `S → (ι → S)` and
`s ↦ (σ i • s)ᵢ`, for any family `σ : ι → G` whose maps `s ↦ σ i • s` generate the monoid of the
maps `s ↦ g • s` with `g : G`, for instance a family generating `G` as a monoid
(`TauCeti.FixedPoints.subalgebra_eq_equalizer`, from the fixed-point criterion
`TauCeti.forall_smul_eq_self_iff_of_closure_toEndHom_eq_top`). Properties of equalizers therefore
pass to invariant subalgebras.

Ring maps that agree on scalars have a subalgebra equalizer (`RingHom.eqLocusSubalgebra`),
even when their scalar action is twisted.

For algebra maps `f g : A →ₐ[R] B` and an element `P : B`, the elements `x` of `A` with
`P * g x = f x * P` form a subalgebra (`TauCeti.intertwiningSubalgebra`): `P` intertwines `g`
with `f` on it. For `P = 1` this is the equalizer of `g` and `f`
(`AlgHom.intertwiningSubalgebra_one`). To show that `P` intertwines `g` with `f` on a subalgebra,
it therefore suffices to check it on generators (`Algebra.adjoin_le`).

An element of the equalizer is a unit of the equalizer exactly when it is a unit of `A`
(`AlgHom.isUnit_equalizer_mk_iff`), so the inclusion of an equalizer is a local homomorphism.

If `φ : A →ₐ[R] A'` and `ψ : B →ₐ[R] B'` satisfy `f' ∘ φ = ψ ∘ f` and `g' ∘ φ = ψ ∘ g` for maps
`f g : A →ₐ[R] B` and `f' g' : A' →ₐ[R] B'`, then `φ` restricts to a map from the equalizer of `f`
and `g` to the equalizer of `f'` and `g'` (`AlgHom.equalizerMap`).

The fixed subring `(σ : A →+* A).eqLocus (RingHom.id A)` of an `R`-algebra automorphism `σ` is
the equalizer `AlgHom.equalizer σ (AlgHom.id R A)`, so it is an `R`-algebra
(`AlgEquiv.instAlgebraEqLocus`).
-/

public section

namespace RingHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]

/-- The subalgebra of elements on which two ring maps agree, provided they agree on scalars. -/
def eqLocusSubalgebra (f g : A →+* B)
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r)) : Subalgebra R A where
  __ := f.eqLocusS g
  algebraMap_mem' := h

@[simp]
theorem mem_eqLocusSubalgebra (f g : A →+* B)
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r)) {x : A} :
    x ∈ f.eqLocusSubalgebra g h ↔ f x = g x :=
  RingHom.mem_eqLocusS

end RingHom

namespace AlgEquiv

open AlgHom

variable {R A B A' B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring A']
  [Semiring B'] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']

/-- Transport of an equalizer along isomorphisms of the source and the target: `eA` restricts to
an isomorphism from `equalizer f g` to the equalizer of the transported maps. -/
def equalizerCongr (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B') (f g : A →ₐ[R] B) :
    equalizer f g ≃ₐ[R] equalizer (arrowCongr eA eB f) (arrowCongr eA eB g) :=
  (eA.subalgebraMap (equalizer f g)).trans <| Subalgebra.equivOfEq _ _ <| by
    ext x
    simp only [Subalgebra.mem_map, mem_equalizer, arrowCongr_apply, coe_comp, Function.comp_apply,
      AlgEquiv.coe_toAlgHom, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy, fun h ↦ ⟨_, h, by simp⟩⟩

/-- The transport of an equalizer is `eA` on underlying elements. -/
@[simp]
theorem coe_equalizerCongr_apply (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B') (f g : A →ₐ[R] B)
    (x : equalizer f g) : (equalizerCongr eA eB f g x : A') = eA x := by
  simp [equalizerCongr]

/-- The inverse transport of an equalizer is `eA.symm` on underlying elements. -/
@[simp]
theorem coe_equalizerCongr_symm_apply (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B') (f g : A →ₐ[R] B)
    (y : equalizer (arrowCongr eA eB f) (arrowCongr eA eB g)) :
    ((equalizerCongr eA eB f g).symm y : A) = eA.symm y :=
  eA.injective <| by rw [← coe_equalizerCongr_apply eA eB f g, apply_symm_apply, apply_symm_apply]

section FixedSubring

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A)

/-- The fixed subring of an `R`-algebra automorphism `σ` is an `R`-algebra: it is the equalizer
`AlgHom.equalizer σ (AlgHom.id R A)`. -/
instance instAlgebraEqLocus : Algebra R ((σ : A →+* A).eqLocus (RingHom.id A)) :=
  inferInstanceAs (Algebra R (equalizer (σ : A →ₐ[R] A) (AlgHom.id R A)))

instance instIsScalarTowerEqLocus : IsScalarTower R ((σ : A →+* A).eqLocus (RingHom.id A)) A :=
  inferInstanceAs (IsScalarTower R (equalizer (σ : A →ₐ[R] A) (AlgHom.id R A)) A)

/-- The scalar `r` of the fixed subring is the scalar `r` of `A`. -/
@[simp]
theorem coe_algebraMap_eqLocus (r : R) :
    (algebraMap R ((σ : A →+* A).eqLocus (RingHom.id A)) r : A) = algebraMap R A r :=
  (rfl)

/-- Scalars act on the fixed subring as on `A`. -/
@[simp]
theorem coe_smul_eqLocus (r : R) (b : (σ : A →+* A).eqLocus (RingHom.id A)) :
    ((r • b : (σ : A →+* A).eqLocus (RingHom.id A)) : A) = r • (b : A) :=
  (rfl)

end FixedSubring

end AlgEquiv

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- An element of the equalizer of two algebra maps is a unit of the equalizer exactly when it is
a unit of `A`: the inverse of an element on which `f` and `g` agree is again such an element. -/
theorem isUnit_equalizer_mk_iff (f g : A →ₐ[R] B) {a : A} (ha : f a = g a) :
    IsUnit (⟨a, ha⟩ : equalizer f g) ↔ IsUnit a :=
  -- The submonoid underlying `equalizer f g` is by definition Mathlib's equalizer `eqLocusM` of
  -- the underlying monoid maps: both have carrier `{a | f a = g a}` and the induced monoid
  -- structure, so the statement is the monoid case.
  MonoidHom.isUnit_eqLocusM_mk_iff (f : A →* B) g ha

instance (f g : A →ₐ[R] B) : IsLocalHom (equalizer f g).val where
  map_nonunit a := (isUnit_equalizer_mk_iff f g a.prop).2

variable {A' B' : Type*} [Semiring A'] [Semiring B'] [Algebra R A'] [Algebra R B']
  {f g : A →ₐ[R] B} {f' g' : A' →ₐ[R] B'} (φ : A →ₐ[R] A') (ψ : B →ₐ[R] B')
  (hf : f'.comp φ = ψ.comp f) (hg : g'.comp φ = ψ.comp g)

/-- The map from the equalizer of `f` and `g` to the equalizer of `f'` and `g'` induced by algebra
maps `φ : A →ₐ[R] A'` and `ψ : B →ₐ[R] B'` with `f' ∘ φ = ψ ∘ f` and `g' ∘ φ = ψ ∘ g`. -/
def equalizerMap : equalizer f g →ₐ[R] equalizer f' g' :=
  (φ.subalgebraComap (equalizer f' g')).comp <| Subalgebra.inclusion fun a ha ↦ by
    rw [Subalgebra.mem_comap, mem_equalizer, ← comp_apply, hf, ← comp_apply g', hg, comp_apply,
      comp_apply, (mem_equalizer f g a).mp ha]

/-- The map between equalizers induced by `φ` and `ψ` is `φ` on underlying elements. -/
@[simp]
theorem coe_equalizerMap_apply (b : equalizer f g) : (equalizerMap φ ψ hf hg b : A') = φ b := by
  rw [equalizerMap, comp_apply, subalgebraComap_coe_apply, Subalgebra.coe_inclusion]

/-- The map between equalizers induced by `φ` and `ψ` commutes with `φ` and the inclusions. -/
@[simp]
theorem val_comp_equalizerMap :
    (equalizer f' g').val.comp (equalizerMap φ ψ hf hg) = φ.comp (equalizer f g).val :=
  AlgHom.ext fun b ↦ by simp only [comp_apply, Subalgebra.val_apply, coe_equalizerMap_apply]

/-- The map between equalizers induced by the two identities is the identity. -/
@[simp]
theorem equalizerMap_id : equalizerMap (AlgHom.id R A) (AlgHom.id R B)
    ((comp_id f).trans (id_comp f).symm) ((comp_id g).trans (id_comp g).symm) =
      AlgHom.id R (equalizer f g) :=
  AlgHom.ext fun b ↦ Subtype.ext (by simp only [coe_equalizerMap_apply, id_apply])

/-- The maps between equalizers induced by `φ`, `ψ` and by `φ'`, `ψ'` compose to the one induced by
`φ' ∘ φ` and `ψ' ∘ ψ`. -/
theorem equalizerMap_comp {A'' B'' : Type*} [Semiring A''] [Semiring B''] [Algebra R A'']
    [Algebra R B''] {f'' g'' : A'' →ₐ[R] B''} (φ' : A' →ₐ[R] A'') (ψ' : B' →ₐ[R] B'')
    (hf' : f''.comp φ' = ψ'.comp f') (hg' : g''.comp φ' = ψ'.comp g') :
    (equalizerMap φ' ψ' hf' hg').comp (equalizerMap φ ψ hf hg) =
      equalizerMap (φ'.comp φ) (ψ'.comp ψ) (by rw [← comp_assoc, hf', comp_assoc, hf, comp_assoc])
        (by rw [← comp_assoc, hg', comp_assoc, hg, comp_assoc]) :=
  AlgHom.ext fun b ↦ Subtype.ext (by simp only [comp_apply, coe_equalizerMap_apply])

end AlgHom

namespace TauCeti.FixedPoints

/-- Let a monoid `G` act on `S` by `R`-algebra endomorphisms, and let `σ : ι → G` be a family whose
maps `s ↦ σ i • s` generate the monoid of the maps `s ↦ g • s` with `g : G` (for instance, a family
generating `G` as a monoid). Then the invariant subalgebra is the equalizer of the diagonal map
`S → (ι → S)` and the `R`-algebra map `s ↦ (σ i • s)ᵢ`. -/
theorem subalgebra_eq_equalizer {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (G : Type*) [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S] {ι : Type*} {σ : ι → G}
    (hσ : Submonoid.closure
      (Set.range ((MulAction.toEndHom (M := G) (α := S)).mrangeRestrict ∘ σ)) = ⊤) :
    FixedPoints.subalgebra R S G = AlgHom.equalizer (AlgHom.pi fun _ ↦ AlgHom.id R S)
      (AlgHom.pi fun i ↦ MulSemiringAction.toAlgHom R S (σ i)) := by
  ext s
  simp only [FixedPoints.mem_subalgebra, AlgHom.mem_equalizer, funext_iff, AlgHom.pi_apply,
    AlgHom.id_apply, MulSemiringAction.toAlgHom_apply]
  exact (forall_smul_eq_self_iff_of_closure_toEndHom_eq_top hσ).trans
    (forall_congr' fun _ ↦ eq_comm)

end TauCeti.FixedPoints

namespace TauCeti

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- The subalgebra of the elements `x` with `P * g x = f x * P`, on which `P` intertwines the
algebra maps `g` and `f`. -/
def intertwiningSubalgebra (P : B) (f g : A →ₐ[R] B) : Subalgebra R A where
  carrier := {x | P * g x = f x * P}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    rw [mul_add, add_mul, hx, hy]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes]
    exact (Algebra.commutes r P).symm

/-- Membership in the intertwining subalgebra is the intertwining identity. -/
@[simp]
theorem mem_intertwiningSubalgebra {P : B} {f g : A →ₐ[R] B} {x : A} :
    x ∈ intertwiningSubalgebra P f g ↔ P * g x = f x * P :=
  Iff.rfl

/-- For `P = 1`, the intertwining subalgebra is the equalizer of `g` and `f`. -/
@[simp]
theorem _root_.AlgHom.intertwiningSubalgebra_one (f g : A →ₐ[R] B) :
    intertwiningSubalgebra 1 f g = AlgHom.equalizer g f := by
  ext x
  simp [AlgHom.mem_equalizer]

end TauCeti
