/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension

import TauCeti.Algebra.Category.Ring.Pushout

/-!
# The Mayer–Vietoris injection for a pushout of rings

Let `R = A *_C B` be a pushout of rings, not necessarily commutative, and let `M` be a left
`R`-module. The `R`-linear map

`R ⊗_C M → (R ⊗_A M) × (R ⊗_B M)`

is injective (`TauCeti.BalancedExtension.injective_changeBase_prod_of_isPushout`). It is the first
map of the Mayer–Vietoris sequence `0 → R ⊗_C M → (R ⊗_A M) × (R ⊗_B M) → M → 0`, which transfers
finiteness and flatness from `A`, `B` and `C` to `R`. No flatness or injectivity of the maps
`C → A` and `C → B` is needed.

The two components are instances of the `R`-linear map `R ⊗_C M → R ⊗_A M`, `r ⊗ m ↦ r ⊗ m`, for a
factorization `C → A → R` of a ring homomorphism, `TauCeti.BalancedExtension.changeBase`.

## Implementation notes

The map `r ↦ (m ↦ r ⊗ m - 1 ⊗ r • m)` is a derivation of `R` which vanishes on `C`. By the universal
property of the pushout there is a derivation which agrees with it on `A` and vanishes on `B`; it is
obtained from a ring homomorphism to the endomorphisms of `M × (R ⊗_C M)`. This derivation gives a
left inverse of the map above, additive but not `R`-linear.

## References

* W. Dicks, *Mayer–Vietoris presentations over colimits of rings*, Proc. London Math. Soc. (3) 34
  (1977), 557–576.
-/

public section

open MulOpposite CategoryTheory

universe u

namespace TauCeti.BalancedExtension

section ChangeBase

variable {C A R M : Type*} [Ring C] [Ring A] [Ring R] [AddCommGroup M] [Module C M] [Module A M]
  {f : C →+* A} {i : A →+* R} {h : C →+* R}

/-- For a factorization `h = i ∘ f` of a ring homomorphism `h : C →+* R` through `A`, and an
`A`-module `M` regarded as a `C`-module through `f`, the `R`-linear map `R ⊗_C M → R ⊗_A M` sending
`r ⊗ m` to `r ⊗ m`. -/
def changeBase (hf : i.comp f = h) (hM : ∀ (c : C) (m : M), c • m = f c • m) :
    BalancedExtension h M →ₗ[R] BalancedExtension i M :=
  lift
    { toFun := fun m ↦ tmul i 1 m
      map_add' := tmul_add 1
      map_smul' := fun c m ↦ by rw [hM, one_tmul_smul, ← hf, RingHom.comp_apply] }

@[simp]
theorem changeBase_tmul (hf : i.comp f = h) (hM : ∀ (c : C) (m : M), c • m = f c • m) (r : R)
    (m : M) : changeBase hf hM (tmul h r m) = tmul i r m := by
  rw [changeBase, lift_tmul]
  exact (tmul_eq_smul_one_tmul r m).symm

/-- `R ⊗_C M → R ⊗_A M` is surjective: only the balancing relations change. -/
theorem changeBase_surjective (hf : i.comp f = h) (hM : ∀ (c : C) (m : M), c • m = f c • m) :
    Function.Surjective (changeBase hf hM) := fun x ↦ by
  induction x using induction_on with
  | tmul r m => exact ⟨tmul h r m, changeBase_tmul hf hM r m⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, _root_.map_add _ x y⟩

end ChangeBase

section AddLift

variable {A R M P : Type*} [Ring A] [Ring R] [AddCommGroup M] [Module A M] [AddCommGroup P]
  {i : A →+* R}

/-- The additive map out of `R ⊗_A M` induced by a balanced biadditive map on `R × M`. -/
private def addLift (D : R →+ M →+ P) (hD : ∀ r a m, D (r * i a) m = D r (a • m)) :
    BalancedExtension i M →+ P :=
  BalancedTensorProduct.liftAddHom (D.comp (Scalars.of i).symm.toAddMonoidHom)
    fun a r m ↦ by
      obtain ⟨r, rfl⟩ := (Scalars.of i).surjective r
      simpa using hD r a m

private theorem addLift_tmul (D : R →+ M →+ P) (hD : ∀ r a m, D (r * i a) m = D r (a • m)) (r : R)
    (m : M) : addLift D hD (tmul i r m) = D r m := by
  rw [addLift, tmul_def, BalancedTensorProduct.liftAddHom_tmul]
  exact congrArg (D · m) ((Scalars.of i).symm_apply_apply r)

variable (i M) in
/-- The pure tensors of `R ⊗_A M` as a biadditive map. -/
private def tmulHom : R →+ M →+ BalancedExtension i M :=
  AddMonoidHom.mk' (fun r ↦ AddMonoidHom.mk' (tmul i r) (tmul_add r))
    fun r s ↦ AddMonoidHom.ext (add_tmul r s)

private theorem tmulHom_apply (r : R) (m : M) : tmulHom M i r m = tmul i r m := (rfl)

end AddLift

variable {C A B R M : Type u} [Ring C] [Ring A] [Ring B] [Ring R] {f : C →+* A} {g : C →+* B}
  {i : A →+* R} {j : B →+* R} {h : C →+* R} [AddCommGroup M] [Module R M] [Module C M]

/-- The universal property of the pushout gives a ring homomorphism `Φ` from `R` to the
endomorphisms of `M × (R ⊗_C M)` whose off-diagonal entry is the derivation
`r ↦ (m ↦ r ⊗ m - 1 ⊗ r • m)` on `A` and vanishes on `B`. -/
private theorem exists_ringHom_of_isPushout
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hC : ∀ (c : C) (m : M), c • m = h c • m) :
    ∃ Φ : R →+* Module.End ℤ (M × BalancedExtension h M),
      (∀ a m t, Φ (i a) (m, t) = (i a • m, i a • t + (tmul h (i a) m - tmul h 1 (i a • m)))) ∧
      ∀ b m t, Φ (j b) (m, t) = (j b • m, j b • t) := by
  let T := BalancedExtension h M
  let ρ : R →+* Module.End ℤ (M × T) := Module.toModuleEnd ℤ (M × T)
  have hρ (r : R) (m : M) (t : T) : ρ r (m, t) = (r • m, r • t) := rfl
  -- Conjugating the diagonal action by `(m, t) ↦ (m, t + 1 ⊗ m)` gives the derivation.
  let e : (M × T) ≃ₗ[ℤ] (M × T) := AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ (x.1, x.2 - tmul h 1 x.1)
      invFun := fun x ↦ (x.1, x.2 + tmul h 1 x.1)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ Prod.ext rfl <| by
        simp only [Prod.fst_add, Prod.snd_add, tmul_add]
        abel }
  let ρ' : R →+* Module.End ℤ (M × T) := (LinearEquiv.conjRingEquiv e).toRingHom.comp ρ
  have hρ' (r : R) (m : M) (t : T) :
      ρ' r (m, t) = (r • m, r • t + (tmul h r m - tmul h 1 (r • m))) := by
    have : ρ' r (m, t) = (r • m, r • (t + tmul h 1 m) - tmul h 1 (r • m)) := rfl
    rw [this, smul_add, smul_tmul, mul_one, add_sub_assoc]
  have hfg : i.comp f = j.comp g := congrArg RingCat.Hom.hom sq.w
  -- The two actions agree on `C`, where the derivation vanishes.
  have hc (c : C) : ρ' (i (f c)) = ρ (j (g c)) := by
    have hcA : i (f c) = h c := RingHom.congr_fun hf c
    have hcB : j (g c) = h c := (RingHom.congr_fun hfg c).symm.trans hcA
    rw [hcA, hcB]
    refine LinearMap.ext fun ⟨m, t⟩ ↦ ?_
    rw [hρ, hρ', ← hC, tmul_smul, one_mul, sub_self, add_zero]
  have w : RingCat.ofHom f ≫ RingCat.ofHom (ρ'.comp i) =
      RingCat.ofHom g ≫ RingCat.ofHom (ρ.comp j) := RingCat.hom_ext (RingHom.ext hc)
  let Φ := sq.desc _ _ w
  have hA (a : A) : Φ (i a) = ρ' (i a) := congrArg (fun φ ↦ φ.hom a) (sq.inl_desc _ _ w)
  have hB (b : B) : Φ (j b) = ρ (j b) := congrArg (fun φ ↦ φ.hom b) (sq.inr_desc _ _ w)
  exact ⟨Φ.hom, fun a m t ↦ (LinearMap.congr_fun (hA a) (m, t)).trans (hρ' _ m t),
    fun b m t ↦ (LinearMap.congr_fun (hB b) (m, t)).trans (hρ _ m t)⟩

/-- A biadditive map `D` on `R × M` which is balanced over `B`, and whose difference with
`r ⊗ m` is balanced over `A`. -/
private theorem exists_biadditive_of_isPushout
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hC : ∀ (c : C) (m : M), c • m = h c • m) :
    ∃ D : R →+ M →+ BalancedExtension h M,
      (∀ r b m, D (r * j b) m = D r (j b • m)) ∧
      ∀ r a m, (D - tmulHom M h) (r * i a) m = (D - tmulHom M h) r (i a • m) := by
  obtain ⟨Φ, hΦA, hΦB⟩ := exists_ringHom_of_isPushout (M := M) sq hf hC
  -- `Φ` is triangular, with the module structure of `R ⊗_C M` on the second factor.
  have hΦ (r : R) (t : BalancedExtension h M) : Φ r (0, t) = (0, r • t) := by
    have hr : r ∈ Subring.closure (Set.range i ∪ Set.range j) :=
      (RingCat.closure_range_union_range_eq_top_of_isPushout sq).ge (Subring.mem_top r)
    induction hr using Subring.closure_induction generalizing t with
    | mem r hr =>
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := hr
      · simp [hΦA]
      · simp [hΦB]
    | zero => simp [Prod.zero_eq_mk]
    | one => simp
    | add r s _ _ hr hs => simp [hr, hs, add_smul]
    | neg r _ hr => simp [hr]
    | mul r s _ _ hr hs => simp [hr, hs, mul_smul]
  let D : R →+ M →+ BalancedExtension h M := AddMonoidHom.mk'
    (fun r ↦ (AddMonoidHom.snd _ _).comp ((Φ r).toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
    fun r s ↦ AddMonoidHom.ext fun m ↦ by simp
  have hD (r : R) (m : M) : D r m = (Φ r (m, 0)).2 := rfl
  refine ⟨D, fun r b m ↦ by simp [hD, hΦB], fun r a m ↦ ?_⟩
  have hsplit : Φ (i a) (m, 0) = (i a • m, 0) + (0, tmul h (i a) m - tmul h 1 (i a • m)) := by
    simp [hΦA]
  simp only [sub_apply, tmulHom_apply, hD, _root_.map_mul, mul_apply_eq_comp, hsplit,
    _root_.map_add, hΦ, Prod.snd_add, smul_sub, smul_tmul, mul_one]
  abel

/-- **Mayer–Vietoris injection for a pushout of rings.** Let `R` be the pushout of the rings `A` and
`B` over `C`, and let `M` be a left `R`-module, regarded as a module over `A`, `B` and `C` by
restriction. Then the map `R ⊗_C M → (R ⊗_A M) × (R ⊗_B M)` is injective. -/
theorem injective_changeBase_prod_of_isPushout [Module A M] [Module B M]
    (sq : IsPushout (RingCat.ofHom f) (RingCat.ofHom g) (RingCat.ofHom i) (RingCat.ofHom j))
    (hf : i.comp f = h) (hg : j.comp g = h)
    (hA : ∀ (a : A) (m : M), a • m = i a • m) (hB : ∀ (b : B) (m : M), b • m = j b • m)
    (hCA : ∀ (c : C) (m : M), c • m = f c • m) (hCB : ∀ (c : C) (m : M), c • m = g c • m) :
    Function.Injective ((changeBase hf hCA).prod (changeBase hg hCB)) := by
  obtain ⟨D, hDB, hDA⟩ := exists_biadditive_of_isPushout (M := M) sq hf fun c m ↦ by
    rw [hCA, hA, ← hf, RingHom.comp_apply]
  let sB : BalancedExtension j M →+ BalancedExtension h M :=
    addLift D fun r b m ↦ by rw [hDB, hB]
  let sA : BalancedExtension i M →+ BalancedExtension h M :=
    addLift (D - tmulHom M h) fun r a m ↦ by rw [hDA, hA]
  -- `x` is recovered from its images as `sB x - sA x`.
  have hinv (x : BalancedExtension h M) :
      sB (changeBase hg hCB x) - sA (changeBase hf hCA x) = x := by
    induction x using induction_on with
    | tmul r m =>
      rw [changeBase_tmul, changeBase_tmul, addLift_tmul, addLift_tmul, sub_apply, sub_apply,
        tmulHom_apply, sub_sub_cancel]
    | add x y hx hy => simp only [_root_.map_add, add_sub_add_comm, hx, hy]
  refine Function.LeftInverse.injective (g := fun y ↦ sB y.2 - sA y.1) fun x ↦ ?_
  rw [LinearMap.prod_apply]
  exact hinv x

end TauCeti.BalancedExtension
