/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.FieldTheory.Normal.RingHom

/-!
# Extensions of complex embeddings compatible with complex conjugation

Let `H / E` be an extension of fields such that no complex embedding of `E` is real. This file
studies the choices of an extension `w φ : H → ℂ` of every complex embedding `φ` of `E` with
`w (conj ∘ φ) = conj ∘ w φ`. Such a choice amounts to arbitrary extensions of the embeddings in a
CM type of `E`.

If `H / E` is normal and `σ ∈ Aut(ℂ)`, the embeddings `σ ∘ w φ` and `w (σ ∘ φ)` of `H` both extend
`σ ∘ φ`, so they differ by an element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`. These elements satisfy
a cocycle relation in `σ`. They are the factors of Tate's half transfer
(`TauCeti.CMType.halfTransfer`).

## Main definitions

* `TauCeti.StarLift E H`: the choices `w` of extensions commuting with complex conjugation.
* `TauCeti.StarLift.ofCMType`: the choice with given values on a CM type.
* `TauCeti.StarLift.restrict`: restriction of the extensions to a subextension.
* `TauCeti.StarLift.diff w σ φ`: the element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`.

## Main results

* `TauCeti.StarLift.ext_of_forall_mem`: a choice is determined by its values on a CM type.
* `TauCeti.StarLift.diff_mul`: the cocycle relation.
* `TauCeti.StarLift.exists_forall_diff_eq`: the effect of a change of extensions.
* `TauCeti.StarLift.exists_comp_eq_of_forall_mem`: if the embeddings in a CM type of `E`, and the
  complex conjugation of an embedding `ι` of `H`, are induced by automorphisms of `H` through `ι`,
  then so are all extensions `w φ`.
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

namespace TauCeti

/-- A choice of an extension `w φ : H →+* ℂ` of every complex embedding `φ` of `E`, such that the
extension of the complex conjugate of `φ` is the complex conjugate of the extension of `φ`. -/
structure StarLift (E H : Type*) [CommRing E] [CommRing H] [Algebra E H] where
  /-- The chosen extension of a complex embedding of `E`. -/
  toFun : (E →+* ℂ) → (H →+* ℂ)
  /-- The chosen extension of `φ` restricts to `φ`. -/
  comp_algebraMap' : ∀ φ, (toFun φ).comp (algebraMap E H) = φ
  /-- The choice commutes with complex conjugation. -/
  map_star' : ∀ φ, toFun (star φ) = star (toFun φ)

namespace StarLift

section CommRing

variable {E H : Type*} [CommRing E] [CommRing H] [Algebra E H]

instance : FunLike (StarLift E H) (E →+* ℂ) (H →+* ℂ) where
  coe := toFun
  coe_injective w w' h := by cases w; cases w'; congr

@[simp]
theorem coe_mk (f : (E →+* ℂ) → (H →+* ℂ)) (h h') : ⇑(⟨f, h, h'⟩ : StarLift E H) = f := (rfl)

@[ext]
theorem ext {w w' : StarLift E H} (h : ∀ φ, w φ = w' φ) : w = w' := DFunLike.ext _ _ h

/-- The extension of `φ` restricts to `φ`. -/
@[simp]
theorem comp_algebraMap (w : StarLift E H) (φ : E →+* ℂ) : (w φ).comp (algebraMap E H) = φ :=
  w.comp_algebraMap' φ

/-- The extension of `φ` agrees with `φ` on `E`. -/
@[simp]
theorem apply_algebraMap (w : StarLift E H) (φ : E →+* ℂ) (x : E) :
    w φ (algebraMap E H x) = φ x :=
  RingHom.congr_fun (w.comp_algebraMap φ) x

/-- The extension of the conjugate of `φ` is the conjugate of the extension of `φ`. -/
@[simp]
theorem map_star (w : StarLift E H) (φ : E →+* ℂ) : w (star φ) = star (w φ) :=
  w.map_star' φ

/-- Two choices of extensions agree if they agree on the embeddings in a CM type. -/
theorem ext_of_forall_mem (Φ : CMType E) {w w' : StarLift E H} (h : ∀ φ ∈ Φ, w φ = w' φ) :
    w = w' := by
  refine ext fun φ ↦ ?_
  by_cases hφ : φ ∈ Φ
  · exact h φ hφ
  · rw [← star_star φ, map_star, map_star w', h _ ((Φ.star_mem_iff φ).2 hφ)]

open scoped Classical in
/-- The choice of extensions whose values on the embeddings in the CM type `Φ` are the given
extensions `f φ`. The other embeddings are extended by conjugation. -/
def ofCMType (Φ : CMType E) (f : Φ → (H →+* ℂ))
    (hf : ∀ φ : Φ, (f φ).comp (algebraMap E H) = φ.val) : StarLift E H where
  toFun φ := if h : φ ∈ Φ then f ⟨φ, h⟩ else star (f ⟨star φ, (Φ.star_mem_iff φ).2 h⟩)
  comp_algebraMap' φ := by
    split_ifs
    · rw [hf]
    · rw [← RingHom.star_comp_right, hf, star_star]
  map_star' φ := by by_cases h : φ ∈ Φ <;> simp [Φ.star_mem_iff, h]

@[simp]
theorem ofCMType_apply (Φ : CMType E) (f : Φ → (H →+* ℂ))
    (hf : ∀ φ : Φ, (f φ).comp (algebraMap E H) = φ.val) (φ : Φ) : ofCMType Φ f hf φ.val = f φ :=
  dite_eq_left φ.property

variable (H' : Type*) [CommRing H'] [Algebra E H'] [Algebra H' H] [IsScalarTower E H' H]

/-- The extensions to a subextension `H' / E` of `H / E` obtained by restriction. -/
def restrict (w : StarLift E H) : StarLift E H' where
  toFun φ := (w φ).comp (algebraMap H' H)
  comp_algebraMap' φ := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, comp_algebraMap]
  map_star' φ := by rw [map_star, RingHom.star_comp_right]

@[simp]
theorem restrict_apply (w : StarLift E H) (φ : E →+* ℂ) :
    w.restrict H' φ = (w φ).comp (algebraMap H' H) := (rfl)

end CommRing

variable {E H : Type*} [Field E] [Field H] [Algebra E H]

/-- If `H / E` is algebraic and `E` has a CM type, that is, if no complex embedding of `E` is real,
then the complex embeddings of `E` can be extended to `H` compatibly with complex conjugation. -/
theorem nonempty [Algebra.IsAlgebraic E H] (Φ : CMType E) : Nonempty (StarLift E H) :=
  ⟨ofCMType Φ (fun φ ↦ lift H φ.val) fun φ ↦ lift_comp_algebraMap H φ.val⟩

/-! ### The elements `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` -/

section Normal

variable [Normal E H]

/-- For `σ ∈ Aut(ℂ)` and an embedding `φ` of `E`, the embeddings `w (σ ∘ φ)` and `σ ∘ w φ` of `H`
both extend `σ ∘ φ`. Their difference is the element `γ = w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`,
characterized by `w (σ ∘ φ) ∘ γ = σ ∘ w φ` (`TauCeti.StarLift.diff_eq_iff`). -/
def diff (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) : Gal(H/E) :=
  (Normal.ringHomEquivProd w w.comp_algebraMap ((σ : ℂ →+* ℂ).comp (w φ))).2

/-- The defining property of `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`. -/
@[simp]
theorem comp_diff (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (w ((σ : ℂ →+* ℂ).comp φ)).comp (w.diff σ φ) = (σ : ℂ →+* ℂ).comp (w φ) := by
  have h := Normal.comp_ringHomEquivProd_apply_snd w w.comp_algebraMap ((σ : ℂ →+* ℂ).comp (w φ))
  rwa [RingHom.comp_assoc, comp_algebraMap] at h

/-- The defining property of `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`, on elements. -/
@[simp]
theorem apply_diff_apply (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) (x : H) :
    w ((σ : ℂ →+* ℂ).comp φ) (w.diff σ φ x) = σ (w φ x) :=
  RingHom.congr_fun (w.comp_diff σ φ) x

/-- `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` is the only `γ` with `w (σ ∘ φ) ∘ γ = σ ∘ w φ`. -/
theorem diff_eq_iff {w : StarLift E H} {σ : RingAut ℂ} {φ : E →+* ℂ} {γ : Gal(H/E)} :
    w.diff σ φ = γ ↔ (w ((σ : ℂ →+* ℂ).comp φ)).comp γ = (σ : ℂ →+* ℂ).comp (w φ) := by
  refine ⟨fun h ↦ h ▸ w.comp_diff σ φ, fun h ↦ AlgEquiv.ext fun x ↦ ?_⟩
  refine (w ((σ : ℂ →+* ℂ).comp φ)).injective ?_
  rw [apply_diff_apply]
  exact (RingHom.congr_fun h x).symm

@[simp]
theorem diff_one (w : StarLift E H) (φ : E →+* ℂ) : w.diff 1 φ = 1 :=
  diff_eq_iff.2 <| RingHom.ext fun _ ↦ by simp [RingAut.one_eq_refl]

/-- The cocycle relation for the elements `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`. -/
theorem diff_mul (w : StarLift E H) (σ σ' : RingAut ℂ) (φ : E →+* ℂ) :
    w.diff (σ * σ') φ = w.diff σ ((σ' : ℂ →+* ℂ).comp φ) * w.diff σ' φ := by
  have h : ((σ * σ' : RingAut ℂ) : ℂ →+* ℂ).comp φ =
    (σ : ℂ →+* ℂ).comp ((σ' : ℂ →+* ℂ).comp φ) := RingHom.ext fun _ ↦ by simp
  refine diff_eq_iff.2 <| RingHom.ext fun x ↦ ?_
  rw [h]
  simp

/-- Complex conjugation contributes nothing, because the choice of extensions commutes with it. -/
@[simp]
theorem diff_starRingAut (w : StarLift E H) (φ : E →+* ℂ) : w.diff starRingAut φ = 1 := by
  rw [diff_eq_iff, RingEquiv.toRingHom_starRingAut, ← RingHom.star_def, ← RingHom.star_def,
    map_star]
  exact RingHom.ext fun _ ↦ by simp

/-- The element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` depends only on the embedding `σ ∘ w φ` of `H`. -/
theorem diff_congr (w : StarLift E H) {σ σ' : RingAut ℂ} {φ : E →+* ℂ}
    (h : (σ : ℂ →+* ℂ).comp (w φ) = (σ' : ℂ →+* ℂ).comp (w φ)) : w.diff σ φ = w.diff σ' φ := by
  have hφ : (σ : ℂ →+* ℂ).comp φ = (σ' : ℂ →+* ℂ).comp φ := by
    rw [← w.comp_algebraMap φ, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  rw [diff_eq_iff, hφ, comp_diff, h]

/-- Two choices of extensions differ by a function `n` from the embeddings of `E` to `Gal(H/E)`,
`w' φ = w φ ∘ n φ`. It is invariant under complex conjugation, and the elements
`γ φ = w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` change to `n (σ ∘ φ)⁻¹ * γ φ * n φ`. -/
theorem exists_forall_diff_eq (w w' : StarLift E H) :
    ∃ n : (E →+* ℂ) → Gal(H/E), (∀ φ, w' φ = (w φ).comp (n φ)) ∧ (∀ φ, n (star φ) = n φ) ∧
      ∀ σ φ, w'.diff σ φ = (n ((σ : ℂ →+* ℂ).comp φ))⁻¹ * w.diff σ φ * n φ := by
  let n (φ : E →+* ℂ) : Gal(H/E) := (Normal.ringHomEquivProd w w.comp_algebraMap (w' φ)).2
  have hn (φ : E →+* ℂ) : w' φ = (w φ).comp (n φ) := by
    have h := Normal.comp_ringHomEquivProd_apply_snd w w.comp_algebraMap (w' φ)
    rw [comp_algebraMap] at h
    exact h.symm
  have hn' (φ : E →+* ℂ) (x : H) : w φ (n φ x) = w' φ x := (RingHom.congr_fun (hn φ) x).symm
  refine ⟨n, hn, fun φ ↦ AlgEquiv.ext fun x ↦ (w (star φ)).injective ?_, fun σ φ ↦
    diff_eq_iff.2 <| RingHom.ext fun x ↦ ?_⟩
  · rw [hn', map_star, map_star, RingHom.star_apply, RingHom.star_apply, hn']
  · simp [hn, AlgEquiv.aut_inv]

/-- Restricting the extensions to a normal subextension `H' / E` restricts the elements
`w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` to `H'`. -/
@[simp]
theorem diff_restrict (H' : Type*) [Field H'] [Algebra E H'] [Algebra H' H]
    [IsScalarTower E H' H] [Normal E H'] (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (w.restrict H').diff σ φ = AlgEquiv.restrictNormalHom H' (w.diff σ φ) :=
  diff_eq_iff.2 <| RingHom.ext fun x ↦ by
    have h : algebraMap H' H (AlgEquiv.restrictNormalHom H' (w.diff σ φ) x) =
      w.diff σ φ (algebraMap H' H x) := AlgEquiv.restrictNormal_commutes _ H' x
    simp [h]

end Normal

/-! ### Extensions induced by automorphisms of `H` -/

section Galois

variable {F : Type*} [Field F] [Algebra F H]

/-- If `a` induces the extension of `φ` through `ι`, and `c` induces the complex conjugation of `ι`,
then `c * a` induces the extension of the conjugate of `φ`. -/
theorem comp_mul_eq_star (w : StarLift E H) {ι : H →+* ℂ} {c a : Gal(H/F)} (hc : IsConj ι c)
    {φ : E →+* ℂ} (ha : ι.comp a = w φ) : ι.comp (c * a : Gal(H/F)) = w (star φ) := by
  rw [w.map_star, ← ha]
  exact RingHom.ext fun x ↦ by simp [hc.eq]

variable [Algebra F E] [IsScalarTower F E H] [Normal E H]

/-- If an automorphism `g` of `H` induces the embedding `φ` of `E` through `ι`, then it can be
corrected by an element of `Gal(H/E)` so that it induces the extension `w φ`. -/
theorem exists_comp_eq (w : StarLift E H) {ι : H →+* ℂ} {g : Gal(H/F)} {φ : E →+* ℂ}
    (hg : (ι.comp g).comp (algebraMap E H) = φ) : ∃ a : Gal(H/F), ι.comp a = w φ := by
  let γ : Gal(H/E) := (Normal.ringHomEquivProd w w.comp_algebraMap (ι.comp g)).2
  have hγ (x : H) : w φ (γ x) = ι (g x) := by
    simpa [hg] using Normal.ringHomEquivProd_apply_snd_apply w w.comp_algebraMap (ι.comp g) x
  refine ⟨g * AlgEquiv.restrictScalarsHom F γ⁻¹, RingHom.ext fun x ↦ ?_⟩
  simp [← hγ]

/-- If the embeddings in a CM type `Φ` of `E`, and the complex conjugation of `ι`, are induced by
automorphisms of `H` through `ι`, then so are all extensions `w φ`. -/
theorem exists_comp_eq_of_forall_mem (w : StarLift E H) (Φ : CMType E) {ι : H →+* ℂ} {c : Gal(H/F)}
    (hc : IsConj ι c) (h : ∀ φ ∈ Φ, ∃ g : Gal(H/F), (ι.comp g).comp (algebraMap E H) = φ)
    (φ : E →+* ℂ) : ∃ a : Gal(H/F), ι.comp a = w φ := by
  by_cases hφ : φ ∈ Φ
  · obtain ⟨g, hg⟩ := h φ hφ
    exact w.exists_comp_eq hg
  · obtain ⟨g, hg⟩ := h _ ((Φ.star_mem_iff φ).2 hφ)
    obtain ⟨a, ha⟩ := w.exists_comp_eq hg
    exact ⟨c * a, by rw [w.comp_mul_eq_star hc ha, star_star]⟩

end Galois

end StarLift

end TauCeti
