/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormDual
public import TauCeti.Algebra.Module.Involution.FormParameter.Basic

/-!
# Hermitian forms with values in a form parameter

Let `J` be a module with involution on `M` over a ring `R`, and `Λ` a form parameter for `J` on the
abelian group `Q`. A *`Λ`-hermitian form* on a left `R`-module `P` is a symmetric `M`-valued pairing
`φ` on `P` together with a function `q : P → Q` such that

* `q (r • v) = r • q v` for the action of `R` on `Q`,
* `q (v + w) = q v + q w + transfer (φ (v, w))`,
* `restriction (q v) = φ (v, v)`.

For the symmetric form parameter, `q` is redundant and these are the symmetric forms; for the
quadratic form parameter they are the quadratic forms with values in the coinvariants of `J`.

The forms on `P` are a group, contravariant in `P` and covariant in `Λ`. This functor of `P` is
quadratic: the pullback along a sum `u + v` of linear maps differs from the sum of the pullbacks by
the form of a pairing which is bilinear in `u` and `v` (`comap_add`). The forms on free modules and
on direct sums are computed in
`TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition`.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter`, for a form parameter `Λ`:

* `HermitianForm Λ P`: the `Λ`-hermitian forms on `P`, an additive commutative group.
* `HermitianForm.comap`, `HermitianForm.map`: functoriality in `P` and in `Λ`.
* `HermitianForm.ofPairing`: the form `(φ + φᵀ, v ↦ transfer (φ (v, v)))` of a pairing `φ`.
* `HermitianForm.symmetricEquiv`: forms for the symmetric form parameter are symmetric pairings.

## Main results

* `HermitianForm.comap_add`: the pullback along `u + v`.
* `HermitianForm.exists_pairing_eq_iff`: when `restriction` is injective, as for symmetric and even
  forms, a form is a symmetric pairing with diagonal values in the range of `restriction`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark 1.3.17.
* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273.
-/

public section

namespace TauCeti.ModuleWithInvolution.FormParameter

section AddCommMonoid

variable {R M Q Q' Q'' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {J : ModuleWithInvolution R M} [AddCommMonoid Q] [AddCommMonoid Q'] [AddCommMonoid Q'']

/-- A hermitian form on `P` with values in a form parameter `Λ`: a symmetric `M`-valued pairing
together with a quadratic refinement with values in `Λ`. -/
structure HermitianForm (Λ : J.FormParameter Q) (P : Type*) [AddCommMonoid P] [Module R P] where
  /-- The underlying symmetric pairing. -/
  pairing : P →ₗ[R] J.FormDual P
  /-- The quadratic refinement. Use the coercion to functions instead. -/
  toFun : P → Q
  formTranspose_pairing : J.formTranspose pairing = pairing
  apply_smul' (r : R) (v : P) : toFun (r • v) = Λ.action r (toFun v)
  apply_add' (v w : P) : toFun (v + w) = toFun v + toFun w + Λ.transfer (pairing v w)
  restriction_toFun' (v : P) : Λ.restriction (toFun v) = pairing v v

namespace HermitianForm

variable {Λ : J.FormParameter Q} {Λ' : J.FormParameter Q'} {Λ'' : J.FormParameter Q''}
  {P P' P'' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']
  [AddCommMonoid P''] [Module R P'']

-- The pairing is not determined by the refinement, so this is not a `FunLike` instance.
instance : CoeFun (Λ.HermitianForm P) fun _ ↦ P → Q where
  coe := toFun

@[ext]
theorem ext {h h' : Λ.HermitianForm P} (hp : h.pairing = h'.pairing) (hq : ∀ v, h v = h' v) :
    h = h' := by
  cases h
  cases h'
  congr
  exact funext hq

attribute [simp] formTranspose_pairing

@[simp]
theorem coe_mk (φ : P →ₗ[R] J.FormDual P) (q : P → Q) (h₁ h₂ h₃ h₄) :
    ⇑(⟨φ, q, h₁, h₂, h₃, h₄⟩ : Λ.HermitianForm P) = q :=
  (rfl)

variable (h : Λ.HermitianForm P)

@[simp]
theorem apply_pairing (v w : P) : J (h.pairing v w) = h.pairing w v := by
  rw [← formTranspose_apply, formTranspose_pairing]

@[simp]
theorem apply_smul (r : R) (v : P) : h (r • v) = Λ.action r (h v) :=
  h.apply_smul' r v

theorem apply_add (v w : P) : h (v + w) = h v + h w + Λ.transfer (h.pairing v w) :=
  h.apply_add' v w

@[simp]
theorem restriction_apply (v : P) : Λ.restriction (h v) = h.pairing v v :=
  h.restriction_toFun' v

@[simp]
theorem apply_zero : h 0 = 0 := by
  simpa using h.apply_smul 0 0

/-! ### The additive structure -/

instance : Zero (Λ.HermitianForm P) where
  zero :=
    { pairing := 0
      toFun _ := 0
      formTranspose_pairing := map_zero _
      apply_smul' := by simp
      apply_add' := by simp
      restriction_toFun' := by simp }

instance : Add (Λ.HermitianForm P) where
  add h h' :=
    { pairing := h.pairing + h'.pairing
      toFun v := h v + h' v
      formTranspose_pairing := by simp
      apply_smul' := by simp
      apply_add' v w := by
        simp only [apply_add, LinearMap.add_apply, add_apply, map_add]
        abel
      restriction_toFun' := by simp }

@[simp]
theorem pairing_zero : (0 : Λ.HermitianForm P).pairing = 0 :=
  (rfl)

@[simp]
theorem zero_apply (v : P) : (0 : Λ.HermitianForm P) v = 0 :=
  (rfl)

@[simp]
theorem pairing_add (h h' : Λ.HermitianForm P) : (h + h').pairing = h.pairing + h'.pairing :=
  (rfl)

@[simp]
theorem add_apply (h h' : Λ.HermitianForm P) (v : P) : (h + h') v = h v + h' v :=
  (rfl)

instance : AddCommMonoid (Λ.HermitianForm P) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  nsmul := nsmulRec

variable (Λ P) in
/-- The underlying pairing of a hermitian form, as an additive map. -/
def pairingHom : Λ.HermitianForm P →+ P →ₗ[R] J.FormDual P where
  toFun := pairing
  map_zero' := pairing_zero
  map_add' := pairing_add

@[simp]
theorem pairingHom_apply (h : Λ.HermitianForm P) : pairingHom Λ P h = h.pairing :=
  (rfl)

variable (Λ) in
/-- Evaluation of a hermitian form at a vector, as an additive map. -/
def evalHom (v : P) : Λ.HermitianForm P →+ Q where
  toFun h := h v
  map_zero' := zero_apply v
  map_add' h h' := add_apply h h' v

@[simp]
theorem evalHom_apply (v : P) (h : Λ.HermitianForm P) : evalHom Λ v h = h v :=
  (rfl)

@[simp]
theorem pairing_nsmul (n : ℕ) (h : Λ.HermitianForm P) : (n • h).pairing = n • h.pairing :=
  map_nsmul (pairingHom Λ P) n h

@[simp]
theorem nsmul_apply (n : ℕ) (h : Λ.HermitianForm P) (v : P) : (n • h) v = n • h v :=
  map_nsmul (evalHom Λ v) n h

/-! ### Functoriality -/

/-- The pullback of hermitian forms along a linear map. -/
def comap (u : P →ₗ[R] P') : Λ.HermitianForm P' →+ Λ.HermitianForm P where
  toFun h :=
    { pairing := J.formDualMap u ∘ₗ h.pairing ∘ₗ u
      toFun v := h (u v)
      formTranspose_pairing := by ext; simp
      apply_smul' := by simp
      apply_add' := by simp [apply_add]
      restriction_toFun' := by simp }
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp]
theorem comap_apply (u : P →ₗ[R] P') (h : Λ.HermitianForm P') (v : P) : comap u h v = h (u v) :=
  (rfl)

theorem pairing_comap (u : P →ₗ[R] P') (h : Λ.HermitianForm P') :
    (comap u h).pairing = J.formDualMap u ∘ₗ h.pairing ∘ₗ u :=
  (rfl)

@[simp]
theorem pairing_comap_apply (u : P →ₗ[R] P') (h : Λ.HermitianForm P') (v w : P) :
    (comap u h).pairing v w = h.pairing (u v) (u w) := by
  simp [pairing_comap]

@[simp]
theorem comap_id : comap (Λ := Λ) (LinearMap.id : P →ₗ[R] P) = AddMonoidHom.id _ := by
  ext <;> simp

theorem comap_comp (v : P' →ₗ[R] P'') (u : P →ₗ[R] P') :
    comap (Λ := Λ) (v ∘ₗ u) = (comap u).comp (comap v) := by
  ext <;> simp

@[simp]
theorem comap_comap (u : P →ₗ[R] P') (v : P' →ₗ[R] P'') (h : Λ.HermitianForm P'') :
    comap u (comap v h) = comap (v ∘ₗ u) h := by
  rw [comap_comp, AddMonoidHom.comp_apply]

@[simp]
theorem comap_zero : comap (Λ := Λ) (0 : P →ₗ[R] P') = 0 := by
  ext <;> simp

/-- The change of form parameter of hermitian forms along a morphism; it does not change the
underlying pairing. -/
def map (f : Λ.Hom Λ') : Λ.HermitianForm P →+ Λ'.HermitianForm P where
  toFun h :=
    { pairing := h.pairing
      toFun v := f (h v)
      formTranspose_pairing := h.formTranspose_pairing
      apply_smul' := by simp
      apply_add' := by simp [apply_add]
      restriction_toFun' := by simp }
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp]
theorem map_apply (f : Λ.Hom Λ') (h : Λ.HermitianForm P) (v : P) : map f h v = f (h v) :=
  (rfl)

@[simp]
theorem pairing_map (f : Λ.Hom Λ') (h : Λ.HermitianForm P) : (map f h).pairing = h.pairing :=
  (rfl)

@[simp]
theorem map_id : map (P := P) (Hom.id Λ) = AddMonoidHom.id _ := by
  ext <;> simp

theorem map_comp (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') :
    map (P := P) (g.comp f) = (map g).comp (map f) := by
  ext <;> simp

@[simp]
theorem map_map (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') (h : Λ.HermitianForm P) :
    map g (map f h) = map (g.comp f) h := by
  rw [map_comp, AddMonoidHom.comp_apply]

/-- Pullback along a linear map commutes with the change of form parameter. -/
theorem comap_map_comm (f : Λ.Hom Λ') (u : P →ₗ[R] P') (h : Λ.HermitianForm P') :
    comap u (map f h) = map f (comap u h) := by
  ext <;> simp

/-! ### The form of a pairing -/

variable (Λ) in
/-- The hermitian form of a pairing `φ`, not necessarily symmetric: its underlying pairing is the
sum of `φ` and its transpose, and its refinement is `v ↦ transfer (φ (v, v))`. -/
def ofPairing : (P →ₗ[R] J.FormDual P) →+ Λ.HermitianForm P where
  toFun φ :=
    { pairing := φ + J.formTranspose φ
      toFun v := Λ.transfer (φ v v)
      formTranspose_pairing := by simp [add_comm]
      apply_smul' r v := by
        rw [← transfer_diagonalAction, diagonalAction_apply]
        simp
      apply_add' v w := by
        simp only [map_add, LinearMap.add_apply, _root_.add_apply, formTranspose_apply,
          transfer_involution]
        abel
      restriction_toFun' v := by simp [norm_apply] }
  map_zero' := by ext <;> simp
  map_add' φ ψ := by
    ext
    · simp only [map_add, pairing_add, LinearMap.add_apply, _root_.add_apply]
      abel
    · simp

@[simp]
theorem ofPairing_apply (φ : P →ₗ[R] J.FormDual P) (v : P) :
    ofPairing Λ φ v = Λ.transfer (φ v v) :=
  (rfl)

@[simp]
theorem pairing_ofPairing (φ : P →ₗ[R] J.FormDual P) :
    (ofPairing Λ φ).pairing = φ + J.formTranspose φ :=
  (rfl)

/-- A pairing and its transpose have the same hermitian form. -/
@[simp]
theorem ofPairing_formTranspose (φ : P →ₗ[R] J.FormDual P) :
    ofPairing Λ (J.formTranspose φ) = ofPairing Λ φ := by
  ext <;> simp [add_comm]

theorem comap_ofPairing (u : P →ₗ[R] P') (φ : P' →ₗ[R] J.FormDual P') :
    comap u (ofPairing Λ φ) = ofPairing Λ (J.formDualMap u ∘ₗ φ ∘ₗ u) := by
  ext <;> simp

@[simp]
theorem map_ofPairing (f : Λ.Hom Λ') (φ : P →ₗ[R] J.FormDual P) :
    map f (ofPairing Λ φ) = ofPairing Λ' φ := by
  ext <;> simp

/-- Hermitian forms are a quadratic functor of the module: the deviation from additivity of the
pullback is the hermitian form of a pairing, which is bilinear in the two maps. -/
theorem comap_add (u v : P →ₗ[R] P') (h : Λ.HermitianForm P') :
    comap (u + v) h =
      comap u h + comap v h + ofPairing Λ (J.formDualMap v ∘ₗ h.pairing ∘ₗ u) := by
  ext
  · simp only [pairing_comap_apply, pairing_add, pairing_ofPairing, LinearMap.add_apply,
      map_add, _root_.add_apply, formTranspose_apply, LinearMap.comp_apply,
      formDualMap_apply, apply_pairing]
    abel
  · simp [apply_add]

/-! ### Forms determined by their pairing -/

/-- Two hermitian forms with the same underlying pairing are equal as soon as they agree on a
spanning set. -/
theorem ext_of_span_eq_top {h h' : Λ.HermitianForm P} (hp : h.pairing = h'.pairing) {S : Set P}
    (hS : Submodule.span R S = ⊤) (hq : ∀ v ∈ S, h v = h' v) : h = h' := by
  refine ext hp fun v ↦ ?_
  induction (hS ▸ Submodule.mem_top : v ∈ Submodule.span R S) using Submodule.span_induction with
  | mem v hv => exact hq v hv
  | zero => simp
  | add v w _ _ hv hw => rw [apply_add, apply_add, hv, hw, hp]
  | smul r v _ hv => rw [apply_smul, apply_smul, hv]

/-- When the restriction is injective, a hermitian form is determined by its pairing. -/
theorem pairing_injective (hΛ : Function.Injective Λ.restriction) :
    Function.Injective (pairing : Λ.HermitianForm P → _) := fun h h' hp ↦
  ext hp fun v ↦ hΛ <| by simp [hp]

/-- When the restriction is injective, hermitian forms are the symmetric pairings whose diagonal
values lie in the range of the restriction. -/
theorem exists_pairing_eq_iff (hΛ : Function.Injective Λ.restriction)
    {φ : P →ₗ[R] J.FormDual P} :
    (∃ h : Λ.HermitianForm P, h.pairing = φ) ↔
      J.formTranspose φ = φ ∧ ∀ v, φ v v ∈ AddMonoidHom.mrange Λ.restriction := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.formTranspose_pairing, fun v ↦ ⟨h v, h.restriction_apply v⟩⟩
  · rintro ⟨hφ, hv⟩
    choose q hq using hv
    have hJ (v w : P) : J (φ v w) = φ w v := by rw [← formTranspose_apply, hφ]
    exact ⟨{
      pairing := φ
      toFun := q
      formTranspose_pairing := hφ
      apply_smul' r v := hΛ <| by simp [hq, diagonalAction_apply]
      apply_add' v w := hΛ <| by
        simp only [map_add, hq, _root_.add_apply, restriction_transfer, norm_apply, hJ]
        abel
      restriction_toFun' := hq }, rfl⟩

end HermitianForm

end AddCommMonoid

section AddCommGroup

variable {R M Q P : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} [AddCommMonoid P] [Module R P]

namespace HermitianForm

variable [AddCommGroup Q] {Λ : J.FormParameter Q}

instance : Neg (Λ.HermitianForm P) where
  neg h :=
    { pairing := -h.pairing
      toFun v := -h v
      formTranspose_pairing := by simp
      apply_smul' := by simp
      apply_add' v w := by
        simp only [apply_add, LinearMap.neg_apply, _root_.neg_apply, map_neg]
        abel
      restriction_toFun' := by simp }

@[simp]
theorem pairing_neg (h : Λ.HermitianForm P) : (-h).pairing = -h.pairing :=
  (rfl)

@[simp]
theorem neg_apply (h : Λ.HermitianForm P) (v : P) : (-h) v = -h v :=
  (rfl)

instance : AddCommGroup (Λ.HermitianForm P) where
  neg_add_cancel _ := by ext <;> simp
  zsmul := zsmulRec

@[simp]
theorem pairing_sub (h h' : Λ.HermitianForm P) : (h - h').pairing = h.pairing - h'.pairing :=
  map_sub (pairingHom Λ P) h h'

@[simp]
theorem sub_apply (h h' : Λ.HermitianForm P) (v : P) : (h - h') v = h v - h' v :=
  map_sub (evalHom Λ v) h h'

@[simp]
theorem pairing_zsmul (n : ℤ) (h : Λ.HermitianForm P) : (n • h).pairing = n • h.pairing :=
  map_zsmul (pairingHom Λ P) n h

@[simp]
theorem zsmul_apply (n : ℤ) (h : Λ.HermitianForm P) (v : P) : (n • h) v = n • h v :=
  map_zsmul (evalHom Λ v) n h

/-! ### Diagonal values for the parameters on subgroups of the coefficient -/

@[simp]
theorem coe_apply_ofAddSubgroup {S : AddSubgroup M} {hS : S ≤ J.invariants}
    {hnorm : J.norm.range ≤ S} {haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S}
    (h : (ofAddSubgroup J S hS hnorm haction).HermitianForm P) (v : P) :
    (h v : M) = h.pairing v v := by
  simpa using h.restriction_apply v

@[simp]
theorem coe_apply_symmetric (h : (symmetric J).HermitianForm P) (v : P) :
    (h v : M) = h.pairing v v := by
  simpa using h.restriction_apply v

@[simp]
theorem coe_apply_even (h : (even J).HermitianForm P) (v : P) :
    (h v : M) = h.pairing v v := by
  simpa using h.restriction_apply v

end HermitianForm

/-- Hermitian forms with values in the symmetric form parameter are the symmetric pairings. -/
noncomputable def HermitianForm.symmetricEquiv :
    (symmetric J).HermitianForm P ≃+ J.symmetricPairings P :=
  AddEquiv.ofBijective ((pairingHom (symmetric J) P).codRestrict _ fun h ↦ by simp) <| by
    have hρ : Function.Injective (symmetric J).restriction := by
      simp
    refine ⟨fun h h' hh ↦ pairing_injective hρ (congrArg Subtype.val hh), fun ⟨φ, hφ⟩ ↦ ?_⟩
    rw [mem_symmetricPairings] at hφ
    obtain ⟨h, rfl⟩ := (exists_pairing_eq_iff hρ).2 ⟨hφ, fun v ↦
      ⟨⟨φ v v, J.mem_invariants.2 (by rw [← formTranspose_apply, hφ])⟩, by simp⟩⟩
    exact ⟨h, rfl⟩

@[simp]
theorem HermitianForm.coe_symmetricEquiv_apply (h : (symmetric J).HermitianForm P) :
    (symmetricEquiv h : P →ₗ[R] J.FormDual P) = h.pairing :=
  (rfl)

@[simp]
theorem HermitianForm.pairing_symmetricEquiv_symm (φ : J.symmetricPairings P) :
    (symmetricEquiv.symm φ).pairing = φ := by
  rw [← coe_symmetricEquiv_apply, AddEquiv.apply_symm_apply]

end AddCommGroup

end TauCeti.ModuleWithInvolution.FormParameter
