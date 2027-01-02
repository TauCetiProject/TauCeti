/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# Tate's half transfer

Let `E` be a number field with a CM type `Φ`, on which complex conjugation commutes with `Aut(ℂ)`,
for instance a CM field, and let `H / E` be a Galois extension. Extend every complex embedding `φ`
of `E` to an embedding `w φ` of `H`, in such a way that `w (conj ∘ φ) = conj ∘ w φ`. For
`σ ∈ Aut(ℂ)` the embeddings `σ ∘ w φ` and `w (σ ∘ φ)` both extend `σ ∘ φ`, so they differ by an
element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`. The product

`∏_{φ ∈ Φ} w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`

is well defined in every abelian quotient of `Gal(H/E)`, and does not depend on the extensions `w`:
if `w φ` is replaced by `w φ ∘ n φ`, the product is multiplied by the values of `n` at `Φ` and
divided by those at `σΦ`, and these agree since `n` is invariant under conjugation and both `Φ` and
`σΦ` contain one embedding from each conjugate pair. This is **Tate's half transfer**. If `E` is a
CM field, `H` its Hilbert class field and `Gal(H/E)` is identified with the class group of `E`, it
describes the action of `σ` on abelian varieties with complex multiplication of type `Φ`. If the
product ran over all embeddings instead of half of them, it would be a transfer homomorphism.

As for Mathlib's `MonoidHom.transfer`, the abelian quotient is replaced by a homomorphism
`ϕ : Gal(H/E) →* A` to an abelian group.

## Main definitions

* `TauCeti.StarLift E H`: the choices `w` of extensions commuting with complex conjugation.
* `TauCeti.StarLift.diff w σ φ`: the element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`.
* `TauCeti.CMType.halfTransfer Φ ϕ σ`: the half transfer, with values in `A`.

## Main results

* `TauCeti.CMType.halfTransfer_eq_prod`, `TauCeti.CMType.halfTransfer_eq_finprod`: the half
  transfer may be computed with any choice of extensions.
* `TauCeti.CMType.halfTransfer_mul`: the cocycle relation `F_Φ(σ σ') = F_{σ'Φ}(σ) F_Φ(σ')`.
* `TauCeti.CMType.halfTransfer_starRingAut`: complex conjugation has trivial half transfer.
* `TauCeti.CMType.halfTransfer_congr`: the half transfer of `σ` depends only on the action of `σ`
  on the complex embeddings of `H`.
* `TauCeti.CMType.halfTransfer_comp_restrictNormalHom`: compatibility with subextensions of `H / E`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §6.3, Theorem 6.6 and equation (6.3).
* J. S. Milne, K.-y. Shih, *Langlands's construction of the Taniyama group*, in: Hodge Cycles,
  Motives, and Shimura Varieties, Lecture Notes in Math. 900 (1982), 229–260. The construction is
  due to J. Tate, *On conjugation of abelian varieties of CM type* (1981).
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

namespace TauCeti

variable {E H : Type*} [Field E] [Field H] [Algebra E H]

variable (E H) in
/-- A choice of an extension `w φ : H →+* ℂ` of every complex embedding `φ` of `E`, such that the
extension of the complex conjugate of `φ` is the complex conjugate of the extension of `φ`. -/
structure StarLift where
  /-- The chosen extension of a complex embedding of `E`. -/
  toFun : (E →+* ℂ) → (H →+* ℂ)
  /-- The chosen extension of `φ` restricts to `φ`. -/
  comp_algebraMap' : ∀ φ, (toFun φ).comp (algebraMap E H) = φ
  /-- The choice commutes with complex conjugation. -/
  map_star' : ∀ φ, toFun (star φ) = star (toFun φ)

namespace StarLift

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

/-- If `H / E` is algebraic and `E` has a CM type, that is, if no complex embedding of `E` is real,
then the complex embeddings of `E` can be extended to `H` compatibly with complex conjugation:
extend the embeddings in the type arbitrarily, and the others by conjugation. -/
theorem nonempty [Algebra.IsAlgebraic E H] (Φ : CMType E) : Nonempty (StarLift E H) := by
  classical
  refine ⟨⟨fun φ ↦ if φ ∈ Φ then lift H φ else star (lift H (star φ)), fun φ ↦ ?_, fun φ ↦ ?_⟩⟩
  · split_ifs
    · exact lift_comp_algebraMap H φ
    · rw [← RingHom.star_comp_right, lift_comp_algebraMap, star_star]
  · by_cases h : φ ∈ Φ <;> simp [Φ.star_mem_iff, h]

section Restrict

variable (H' : Type*) [Field H'] [Algebra E H'] [Algebra H' H] [IsScalarTower E H' H]

/-- The extensions to a subextension `H' / E` of `H / E` obtained by restriction. -/
def restrict (w : StarLift E H) : StarLift E H' where
  toFun φ := (w φ).comp (algebraMap H' H)
  comp_algebraMap' φ := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, comp_algebraMap]
  map_star' φ := by rw [map_star, RingHom.star_comp_right]

@[simp]
theorem restrict_apply (w : StarLift E H) (φ : E →+* ℂ) :
    w.restrict H' φ = (w φ).comp (algebraMap H' H) := (rfl)

end Restrict

section IsGalois

variable [IsGalois E H]

private theorem exists_comp_eq {φ ψ : H →+* ℂ}
    (h : φ.comp (algebraMap E H) = ψ.comp (algebraMap E H)) : ∃ γ : Gal(H/E), φ.comp γ = ψ :=
  (exists_comp_symm_eq_of_comp_eq φ ψ h).imp' AlgEquiv.symm fun _ ↦ id

/-- For `σ ∈ Aut(ℂ)` and an embedding `φ` of `E`, the embeddings `w (σ ∘ φ)` and `σ ∘ w φ` of `H`
both extend `σ ∘ φ`. Their difference is the element `γ = w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`,
characterized by `w (σ ∘ φ) ∘ γ = σ ∘ w φ` (`TauCeti.StarLift.diff_eq_iff`). -/
def diff (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) : Gal(H/E) :=
  (exists_comp_eq (φ := w ((σ : ℂ →+* ℂ).comp φ)) (ψ := (σ : ℂ →+* ℂ).comp (w φ)) <| by
    rw [comp_algebraMap, RingHom.comp_assoc, comp_algebraMap]).choose

/-- The defining property of `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`. -/
theorem comp_diff (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (w ((σ : ℂ →+* ℂ).comp φ)).comp (w.diff σ φ) = (σ : ℂ →+* ℂ).comp (w φ) :=
  (exists_comp_eq <| by rw [comp_algebraMap, RingHom.comp_assoc, comp_algebraMap]).choose_spec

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

/-- The element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` depends only on the action of `σ` on the complex embeddings
of `H`. -/
theorem diff_congr (w : StarLift E H) {σ σ' : RingAut ℂ} (φ : E →+* ℂ)
    (h : ∀ ψ : H →+* ℂ, (σ : ℂ →+* ℂ).comp ψ = (σ' : ℂ →+* ℂ).comp ψ) :
    w.diff σ φ = w.diff σ' φ := by
  have hφ : (σ : ℂ →+* ℂ).comp φ = (σ' : ℂ →+* ℂ).comp φ := by
    rw [← w.comp_algebraMap φ, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  rw [diff_eq_iff, hφ, comp_diff, h]

/-- Two choices of extensions differ by a function `n` from the embeddings of `E` to `Gal(H/E)`
which is invariant under complex conjugation, and the elements `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` change by
the coboundary of `n`. -/
theorem exists_forall_diff_eq (w w' : StarLift E H) :
    ∃ n : (E →+* ℂ) → Gal(H/E), (∀ φ, n (star φ) = n φ) ∧
      ∀ σ φ, w'.diff σ φ = (n ((σ : ℂ →+* ℂ).comp φ))⁻¹ * w.diff σ φ * n φ := by
  have h (φ : E →+* ℂ) : ∃ γ : Gal(H/E), (w φ).comp γ = w' φ :=
    exists_comp_eq <| by rw [comp_algebraMap, comp_algebraMap]
  choose n hn using h
  have hn' (φ : E →+* ℂ) (x : H) : w φ (n φ x) = w' φ x := RingHom.congr_fun (hn φ) x
  refine ⟨n, fun φ ↦ AlgEquiv.ext fun x ↦ (w (star φ)).injective ?_, fun σ φ ↦ diff_eq_iff.2 <|
    RingHom.ext fun x ↦ ?_⟩
  · rw [hn', map_star, map_star, RingHom.star_apply, RingHom.star_apply, hn']
  · have h : n ((σ : ℂ →+* ℂ).comp φ) * ((n ((σ : ℂ →+* ℂ).comp φ))⁻¹ * w.diff σ φ * n φ) =
        w.diff σ φ * n φ := by rw [mul_assoc, mul_inv_cancel_left]
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hn', ← hn']
    exact (congrArg (w _) (AlgEquiv.congr_fun h x)).trans (w.apply_diff_apply σ φ _)

/-- Restricting the extensions to `H'` restricts the elements `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` to `H'`. -/
@[simp]
theorem diff_restrict (H' : Type*) [Field H'] [Algebra E H'] [Algebra H' H]
    [IsScalarTower E H' H] [IsGalois E H'] (w : StarLift E H) (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (w.restrict H').diff σ φ = AlgEquiv.restrictNormalHom H' (w.diff σ φ) :=
  diff_eq_iff.2 <| RingHom.ext fun x ↦ by
    have h : algebraMap H' H (AlgEquiv.restrictNormalHom H' (w.diff σ φ) x) =
      w.diff σ φ (algebraMap H' H x) := AlgEquiv.restrictNormal_commutes _ H' x
    simp [h]

end IsGalois

end StarLift

namespace CMType

variable [Fintype (InfinitePlace E)] [IsGalois E H] {A B : Type*} [CommGroup A] [CommGroup B]

/-- **Tate's half transfer** `∏_{φ ∈ Φ} ϕ (w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ)` of `σ ∈ Aut(ℂ)` with respect to
a CM type `Φ` of `E` and a homomorphism `ϕ` from `Gal(H/E)` to an abelian group. Here `w` is a
choice of extensions of the complex embeddings of `E` to `H` which commutes with complex
conjugation. The product is indexed by the infinite places of `E`, each of which is induced by
exactly one embedding in `Φ`. If conjugation commutes with `Aut(ℂ)` on the embeddings of `E`, then
every `w` gives the same value (`TauCeti.CMType.halfTransfer_eq_prod`). -/
def halfTransfer (Φ : CMType E) (ϕ : Gal(H/E) →* A) (σ : RingAut ℂ) : A :=
  ∏ v, ϕ ((StarLift.nonempty Φ).some.diff σ (Φ.embedding v))

variable (Φ : CMType E) (ϕ : Gal(H/E) →* A) (σ σ' : RingAut ℂ)

/-- **The half transfer does not depend on the choice of extensions.** -/
theorem halfTransfer_eq_prod [StarCompCommute E] (w : StarLift E H) :
    Φ.halfTransfer ϕ σ = ∏ v, ϕ (w.diff σ (Φ.embedding v)) := by
  obtain ⟨n, hn, h⟩ := w.exists_forall_diff_eq (StarLift.nonempty Φ).some
  have key : ∏ v, ϕ (n ((σ : ℂ →+* ℂ).comp (Φ.embedding v))) = ∏ v, ϕ (n (Φ.embedding v)) := by
    rw [← Φ.prod_embedding_smul σ fun φ ↦ ϕ (n φ)]
    exact Finset.prod_congr rfl fun v _ ↦
      apply_embedding_eq_of_forall_star (f := fun φ ↦ ϕ (n φ)) (fun φ ↦ by rw [hn]) _ _ v
  simp only [halfTransfer, h, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    key]
  rw [inv_mul_cancel_comm]

/-- The half transfer of `σ` is the product of the `ϕ (γ v)`, for elements `γ v` of `Gal(H/E)` with
`w (σ ∘ Φ_v) ∘ γ v = σ ∘ w Φ_v`. For instance, if `σ` fixes the embeddings in `Φ`, then `γ v` is the
automorphism of `H` which `σ` induces through `w Φ_v`. -/
theorem halfTransfer_eq_prod_of_forall_comp_eq [StarCompCommute E] (w : StarLift E H)
    {γ : InfinitePlace E → Gal(H/E)}
    (h : ∀ v, (w ((σ : ℂ →+* ℂ).comp (Φ.embedding v))).comp (γ v) =
      (σ : ℂ →+* ℂ).comp (w (Φ.embedding v))) :
    Φ.halfTransfer ϕ σ = ∏ v, ϕ (γ v) := by
  simp only [Φ.halfTransfer_eq_prod ϕ σ w, StarLift.diff_eq_iff.2 (h _)]

/-- The half transfer as a product over the embeddings in the CM type. -/
theorem halfTransfer_eq_finprod [StarCompCommute E] (w : StarLift E H) :
    Φ.halfTransfer ϕ σ = ∏ᶠ φ ∈ (Φ : Set (E →+* ℂ)), ϕ (w.diff σ φ) := by
  rw [Φ.halfTransfer_eq_prod ϕ σ w, Φ.finprod_mem_eq_prod_embedding fun φ ↦ ϕ (w.diff σ φ)]

@[simp]
theorem halfTransfer_one : Φ.halfTransfer ϕ 1 = 1 := by
  simp [halfTransfer]

/-- **The half transfer is a cocycle** for the action of `Aut(ℂ)` on CM types:
`F_Φ(σ σ') = F_{σ'Φ}(σ) F_Φ(σ')`. -/
theorem halfTransfer_mul [StarCompCommute E] :
    Φ.halfTransfer ϕ (σ * σ') = (σ' • Φ).halfTransfer ϕ σ * Φ.halfTransfer ϕ σ' := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp only [halfTransfer_eq_prod _ _ _ w, StarLift.diff_mul, map_mul, Finset.prod_mul_distrib]
  rw [Φ.prod_embedding_smul σ' fun φ ↦ ϕ (w.diff σ φ)]

/-- The half transfer of complex conjugation is trivial, because the chosen extensions commute with
it. -/
@[simp]
theorem halfTransfer_starRingAut : Φ.halfTransfer ϕ starRingAut = 1 := by
  simp [halfTransfer]

/-- Composing with complex conjugation on the left does not change the half transfer. -/
@[simp]
theorem halfTransfer_starRingAut_mul :
    Φ.halfTransfer ϕ (starRingAut * σ) = Φ.halfTransfer ϕ σ := by
  simp [halfTransfer, StarLift.diff_mul]

/-- Composing with complex conjugation on the right replaces the type by its complement. -/
@[simp]
theorem halfTransfer_mul_starRingAut :
    Φ.halfTransfer ϕ (σ * starRingAut) = (star Φ).halfTransfer ϕ σ := by
  simp [halfTransfer, StarLift.diff_mul, ← RingHom.star_def]

variable {σ σ'} in
/-- The half transfer of `σ` depends only on the action of `σ` on the complex embeddings of `H`. If
`H` is normal over `ℚ`, this is the automorphism of `H` induced by `σ`. -/
theorem halfTransfer_congr
    (h : ∀ ψ : H →+* ℂ, (σ : ℂ →+* ℂ).comp ψ = (σ' : ℂ →+* ℂ).comp ψ) :
    Φ.halfTransfer ϕ σ = Φ.halfTransfer ϕ σ' :=
  Finset.prod_congr rfl fun _ _ ↦ congrArg ϕ (StarLift.diff_congr _ _ h)

/-- The half transfer is natural in the abelian group of values. -/
theorem map_halfTransfer (f : A →* B) :
    f (Φ.halfTransfer ϕ σ) = Φ.halfTransfer (f.comp ϕ) σ := by
  simp [halfTransfer, map_prod]

/-- For a Galois subextension `H' / E` of `H / E`, the half transfer for `H'` is that for `H`
followed by restriction to `H'`. -/
theorem halfTransfer_comp_restrictNormalHom [StarCompCommute E] (H' : Type*) [Field H']
    [Algebra E H'] [Algebra H' H] [IsScalarTower E H' H] [IsGalois E H'] (ϕ' : Gal(H'/E) →* A) :
    Φ.halfTransfer (ϕ'.comp (AlgEquiv.restrictNormalHom (K₁ := H) H')) σ = Φ.halfTransfer ϕ' σ := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp [Φ.halfTransfer_eq_prod _ σ w, Φ.halfTransfer_eq_prod ϕ' σ (w.restrict H')]

end CMType

end TauCeti
