/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.FieldTheory.Galois.Restriction

/-!
# Infinite places in a normal tower

For a tower `K ⊆ F ⊆ L` with `F / K` normal, restriction of automorphisms along
`AlgEquiv.restrictNormal` is compatible with the Galois action on infinite places: moving a
place of `L` by `σ` and then inducing a place of `F` gives the same place as inducing first and
then moving by the restricted automorphism.

The general tower API also identifies places over a fixed base place with pairs of successive
places through the intermediate field. Two consequences of the Galois-action compatibility are
recorded here too. A place of `F` induced by a place
of `L` ramified over `K` is itself ramified over `K` as soon as it stays complex, because both
places lie over the same place of `K`. And an automorphism restricting trivially to `F` is
itself trivial whenever it fixes a place that is unramified over `F`, because such a place has
trivial stabilizer in `Gal(L/F)`.

Nothing here mentions complex conjugation: these are general facts about the action on places,
used by `TauCeti/NumberTheory/NumberField/ComplexConjugation/Basic.lean`.

## Main results

* `AlgEquiv.restrictNormal_smul_comap`: the action is equivariant along the tower.
* `AlgEquiv.isUnramified_smul_iff`, `AlgEquiv.infinitePlace_inertiaDeg_smul`: ramification and the
  local degree over a normal subextension are invariant under the automorphisms of the top field.
* `NumberField.InfinitePlace.liesOverTowerEquiv`: places over a fixed place correspond to pairs of
  successive places through an intermediate field.
* `TauCeti.NumberField.isRamified_comap_of_isComplex`: a complex induced place is itself ramified.
* `TauCeti.NumberField.eq_one_of_restrictNormal_eq_one`: an automorphism restricting trivially
  to `F` and fixing a place unramified over `F` is the identity.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §3.
-/

public section

open NumberField NumberField.InfinitePlace

namespace NumberField.InfinitePlace

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
  [Algebra K M] [IsScalarTower K L M]

/-- Infinite places over `v` correspond to pairs of successive infinite places through an
intermediate field. -/
def liesOverTowerEquiv (v : InfinitePlace K) :
    (Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.val}) ≃
      {u : InfinitePlace M // u.LiesOver v} where
  toFun p := by
    let _ : p.2.val.LiesOver p.1.val := p.2.property
    let _ : p.1.val.LiesOver v := p.1.property
    exact ⟨p.2.val, AbsoluteValue.LiesOver.trans v.val p.1.val.val p.2.val.val⟩
  invFun u := by
    let _ : u.val.LiesOver v := u.property
    let w := u.val.comap (algebraMap L M)
    have hw : w.LiesOver v := by
      have h : w.comap (algebraMap K L) = v := by
        rw [← comap_comp, ← IsScalarTower.algebraMap_eq K L M,
          LiesOver.comap_eq u.val v]
      exact ⟨congrArg Subtype.val h⟩
    exact ⟨⟨w, hw⟩, ⟨u.val, InfinitePlace.liesOver_comap u.val⟩⟩
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
    let _ : u.LiesOver w := hu
    have h : u.comap (algebraMap L M) = w := LiesOver.comap_eq u w
    subst w
    rfl
  right_inv u := Subtype.ext (by rfl)

@[simp]
theorem liesOverTowerEquiv_apply (v : InfinitePlace K)
    (p : Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.val}) :
    (liesOverTowerEquiv (L := L) (M := M) v p).val = p.2.val :=
  by simp [liesOverTowerEquiv]

/-- The inverse of `liesOverTowerEquiv` passes through the place `u` induces on `L`. -/
@[simp]
theorem liesOverTowerEquiv_symm_apply_fst (v : InfinitePlace K)
    (u : {u : InfinitePlace M // u.LiesOver v}) :
    ((liesOverTowerEquiv (L := L) v).symm u).1.val = u.val.comap (algebraMap L M) :=
  by simp [liesOverTowerEquiv]

/-- The inverse of `liesOverTowerEquiv` keeps `u` as the top place. -/
@[simp]
theorem liesOverTowerEquiv_symm_apply_snd (v : InfinitePlace K)
    (u : {u : InfinitePlace M // u.LiesOver v}) :
    ((liesOverTowerEquiv (L := L) v).symm u).2.val = u.val :=
  by simp [liesOverTowerEquiv]

end NumberField.InfinitePlace

namespace TauCeti.NumberField

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

/-- **The Galois action on infinite places is equivariant along a normal tower.** Restricting `σ`
to `F` and then moving the place `w` induces on `F` gives the same place as moving `w` by `σ` and
inducing afterwards. -/
@[simp]
theorem _root_.AlgEquiv.restrictNormal_smul_comap [Normal K F] (σ : L ≃ₐ[K] L)
    (w : InfinitePlace L) :
    σ.restrictNormal F • w.comap (algebraMap F L)
      = (σ • w).comap (algebraMap F L) := by
  have hrestrict : AlgEquiv.restrictNormalHom F σ = σ.restrictNormal F := rfl
  rw [← hrestrict]
  have bridge : ∀ x : F, algebraMap F L ((AlgEquiv.restrictNormalHom F σ).symm x)
      = σ.symm (algebraMap F L x) := fun x => by
    -- The goal carries `(restrictNormalHom F σ).symm` — symm-of-image — whereas
    -- `AlgEquiv.restrictNormal_commutes` is about image-of-symm. `aut_inv` and `map_inv` cross
    -- that spelling; unfolding the bundled hom then exposes `restrictNormal`.
    rw [← AlgEquiv.aut_inv, ← map_inv, AlgEquiv.aut_inv]
    exact AlgEquiv.restrictNormal_commutes σ.symm F x
  ext x
  simp only [smul_eq_comap, comap_apply, RingHom.coe_coe]
  exact congrArg w (bridge x)

/-- **A complex induced place above a real place is ramified.** The place `w` induces on `F` lies
over the same place of `K` that `w` does, so if that place is real and the induced place is
complex, then the induced place is ramified over `K`. -/
theorem isRamified_comap_of_isComplex {w : InfinitePlace L}
    (hreal : (w.comap (algebraMap K L)).IsReal)
    (hv : (w.comap (algebraMap F L)).IsComplex) :
    (w.comap (algebraMap F L)).IsRamified K := by
  rw [isRamified_iff]
  refine ⟨hv, ?_⟩
  rw [← comap_comp, ← IsScalarTower.algebraMap_eq]
  exact hreal

/-- An automorphism restricting trivially to `F` and fixing a place unramified over `F` is the
identity. -/
theorem eq_one_of_restrictNormal_eq_one [Normal K F] {w : InfinitePlace L}
    (hu : w.IsUnramified F) {σ : L ≃ₐ[K] L} (hσ : σ • w = w)
    (h1 : σ.restrictNormal F = 1) : σ = 1 := by
  have hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x :=
    (AlgEquiv.restrictNormal_eq_one_iff_algebraMap K F L σ).1 h1
  set τ : L ≃ₐ[F] L := AlgEquiv.ofCommutes σ.toRingEquiv hfix
  have hsmul : τ • w = σ • w := rfl
  have happly (x : L) : τ x = σ x := rfl
  have hmem : τ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w := by
    rw [MulAction.mem_stabilizer_iff, hsmul]
    exact hσ
  rw [hu.stabilizer_eq_bot, Subgroup.mem_bot] at hmem
  ext x
  calc
    σ x = τ x := (happly x).symm
    _ = (1 : L ≃ₐ[F] L) x := DFunLike.congr_fun hmem x
    _ = (1 : L ≃ₐ[K] L) x := rfl

end TauCeti.NumberField

namespace AlgEquiv

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [Normal F K]

/-- An automorphism of `L` over `F` preserves ramification over the normal subextension `K`. -/
@[simp]
theorem isUnramified_smul_iff (σ : L ≃ₐ[F] L) (w : InfinitePlace L) :
    (σ • w).IsUnramified K ↔ w.IsUnramified K := by
  rw [InfinitePlace.isUnramified_iff, InfinitePlace.isUnramified_iff,
    ← restrictNormal_smul_comap F (F := K), InfinitePlace.isReal_smul_iff,
    InfinitePlace.isComplex_smul_iff]

/-- An automorphism `σ` of `L` over `F` preserves local degrees at infinite places: the degree of
`σ • w` over `σ.restrictNormal K • v` equals the degree of `w` over `v`. Both are zero if `w` does
not lie over `v`. -/
@[simp]
theorem infinitePlace_inertiaDeg_smul (σ : L ≃ₐ[F] L) (v : InfinitePlace K) (w : InfinitePlace L) :
    (σ.restrictNormal K • v).inertiaDeg (σ • w) = v.inertiaDeg w := by
  by_cases hv : w.comap (algebraMap K L) = v; swap
  · have h₁ : ¬w.LiesOver v := fun _ ↦ hv (InfinitePlace.LiesOver.comap_eq w v)
    have h₂ : ¬(σ • w).LiesOver (σ.restrictNormal K • v) := fun _ ↦ hv <| by
      have h := InfinitePlace.LiesOver.comap_eq (σ • w) (σ.restrictNormal K • v)
      rw [← restrictNormal_smul_comap] at h
      exact MulAction.injective _ h
    rw [InfinitePlace.inertiaDeg, InfinitePlace.inertiaDeg, dite_eq_right h₁, dite_eq_right h₂]
  subst hv
  rw [restrictNormal_smul_comap]
  by_cases h : w.IsUnramified K
  · rw [InfinitePlace.inertiaDeg_eq_one ⟨inferInstance, h⟩,
      InfinitePlace.inertiaDeg_eq_one ⟨inferInstance, (isUnramified_smul_iff σ w).mpr h⟩]
  · rw [InfinitePlace.inertiaDeg_eq_two ⟨inferInstance, h⟩,
      InfinitePlace.inertiaDeg_eq_two ⟨inferInstance, mt (isUnramified_smul_iff σ w).mp h⟩]

end AlgEquiv
