/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude.Split
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.MatrixPoints
public import TauCeti.NumberTheory.NumberField.CMField.ValuedCMType
public import TauCeti.RingTheory.TotallySplit

/-!
# The quasi-split unitary similitude group over a field splitting the CM field

Let `F` be a CM field and `Ω` a field of characteristic zero over which `F` splits, so that
`Ω ⊗[ℚ] F` is the product of copies of `Ω` indexed by the embeddings `φ : F → Ω`. The conjugation of
`Ω ⊗[ℚ] F` exchanges the factors of `φ` and `φ ∘ conj`. A point of the quasi-split unitary
similitude group over `Ω`, a solution `(g, c)` of `gᵀ J σ(g) = c J` with `g ∈ GL_(2n)(Ω ⊗[ℚ] F)`,
has components `g_φ ∈ GL_(2n)(Ω)`, which satisfy

`g_(φ ∘ conj)ᵀ J g_φ = c J`.

So for a CM type `Φ` with values in `Ω`, which contains one of `φ` and `φ ∘ conj` for every `φ`, the
point is determined by `c` and by the components `g_φ` for `φ ∈ Φ`, and these are arbitrary:

* `G(Ω) = ∏_(φ ∈ Φ) GL_(2n)(Ω) × Ωˣ`, with the similitude character as the last coordinate;
* `G⁰(Ω) = ∏_(φ ∈ Φ) GL_(2n)(Ω)`, for the unitary group `G⁰`.

This applies to `Ω = ℂ`, and to `Ω = ℚ_[q]` for a prime `q` which splits completely in `F`.

## Main definitions

* `TauCeti.embeddingComponent φ`: the component at `φ` of an invertible matrix over `Ω ⊗[ℚ] F`.
* `TauCeti.quasiSplitUnitarySimilitudeMatricesEquivPi`: the isomorphism
  `G(Ω) ≃ ∏_(φ ∈ Φ) GL_(2n)(Ω) × Ωˣ`.
* `TauCeti.quasiSplitUnitaryMatricesEquivPi`: the isomorphism `G⁰(Ω) ≃ ∏_(φ ∈ Φ) GL_(2n)(Ω)`.

## Main results

* `TauCeti.transpose_embeddingComponent_comp_complexConj_mul_mul`: the relation between the
  components of a similitude at `φ` and at `φ ∘ conj`.
* `TauCeti.IsValuedCMType.natCard_eq_finrank_maximalRealSubfield`: there are `[F⁺ : ℚ]` factors
  `GL_(2n)(Ω)`, for `F⁺` the maximal totally real subfield of `F`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Algebra.TensorProduct (liftEquivRight)
open Matrix NumberField NumberField.IsCMField
open scoped TensorProduct

namespace TauCeti

/-! ### Components at embeddings -/

section Component

variable {m : Type*} [Fintype m] [DecidableEq m] {A Ω : Type*} [CommRing A] [Algebra ℚ A]
  [CommRing Ω] [Algebra ℚ Ω]

/-- **The component at an embedding** `φ : A → Ω` of an invertible matrix over `Ω ⊗[ℚ] A`: the
matrix over `Ω` obtained by applying `x ⊗ a ↦ x φ(a)` to the entries. -/
def embeddingComponent (φ : A →ₐ[ℚ] Ω) : GL m (Ω ⊗[ℚ] A) →* GL m Ω :=
  GeneralLinearGroup.map (liftEquivRight ℚ Ω A Ω φ : Ω ⊗[ℚ] A →+* Ω)

/-- The entries of the component at `φ`. -/
@[simp]
theorem coe_embeddingComponent (φ : A →ₐ[ℚ] Ω) (g : GL m (Ω ⊗[ℚ] A)) :
    (embeddingComponent φ g : Matrix m m Ω) =
      (g : Matrix m m (Ω ⊗[ℚ] A)).map (liftEquivRight ℚ Ω A Ω φ) :=
  (rfl)

/-- The component at `φ` of a scalar matrix with entry in `Ω` is the same scalar matrix. -/
@[simp]
theorem embeddingComponent_scalar (φ : A →ₐ[ℚ] Ω) (r : Ωˣ) :
    embeddingComponent φ (GeneralLinearGroup.scalar m (Units.map (algebraMap Ω (Ω ⊗[ℚ] A)) r)) =
      GeneralLinearGroup.scalar m r := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [scalar_apply, Algebra.TensorProduct.liftEquivRight_apply]
  · simp [scalar_apply, hij]

end Component

/-! ### Conjugate embeddings -/

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {n : ℕ} {Ω : Type*} [Field Ω]
  [Algebra ℚ Ω]

/-- The conjugation of `Ω ⊗[ℚ] F` is an involution. -/
private theorem complexConjBaseChangeLeft_involutive :
    Function.Involutive (complexConjBaseChangeLeft F Ω) :=
  complexConjBaseChangeLeft_apply_apply

/-- Evaluation at the embedding `φ ∘ conj` is evaluation at `φ` after the conjugation of
`Ω ⊗[ℚ] F`. -/
theorem liftEquivRight_comp_complexConj (φ : F →ₐ[ℚ] Ω) :
    liftEquivRight ℚ Ω F Ω (φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F)) =
      (liftEquivRight ℚ Ω F Ω φ).comp (complexConjBaseChangeLeft F Ω) := by
  ext x
  simp [Algebra.TensorProduct.liftEquivRight_apply]

/-- **The components of a unitary similitude at conjugate embeddings.** For a unitary similitude
`(g, c)` over `Ω`, the components of `g` at `φ` and at `φ ∘ conj` satisfy
`g_(φ ∘ conj)ᵀ J g_φ = c J`. -/
theorem transpose_embeddingComponent_comp_complexConj_mul_mul (φ : F →ₐ[ℚ] Ω)
    (p : quasiSplitUnitarySimilitudeMatrices F n Ω) :
    (embeddingComponent (φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F)) p.val.1 :
        Matrix _ _ Ω)ᵀ * JAntidiag n Ω * (embeddingComponent φ p.val.1 : Matrix _ _ Ω) =
      (p.val.2 : Ω) • JAntidiag n Ω := by
  have h := similitudeGroupOf.transpose_map_mul_mul_map (liftEquivRight ℚ Ω F Ω φ) p
  rwa [JAntidiag_map, ← liftEquivRight_comp_complexConj] at h

/-! ### Coordinates at a CM type -/

section Split

variable {Φ : Set (F →ₐ[ℚ] Ω)}

/-- The projection of `Ω ⊗[ℚ] F` to its factors indexed by `Φ`. -/
private def evalSet (Φ : Set (F →ₐ[ℚ] Ω)) : Ω ⊗[ℚ] F →ₐ[Ω] (Φ → Ω) :=
  AlgHom.pi fun φ ↦ liftEquivRight ℚ Ω F Ω φ

variable [Algebra.IsFiniteSplit Ω (Ω ⊗[ℚ] F)]

/-- If `Ω` splits `F` and `Φ` is a CM type with values in `Ω`, then `Ω ⊗[ℚ] F` is the product of two
copies of `Φ → Ω`, exchanged by the conjugation. -/
private theorem evalSet_bijective (hΦ : IsValuedCMType Φ) : Function.Bijective fun a : Ω ⊗[ℚ] F ↦
    (evalSet Φ a, evalSet Φ (complexConjBaseChangeLeft F Ω a)) := by
  classical
  let e := Algebra.IsFiniteSplit.tensorProductEquivPi ℚ Ω F
  have he (a : Ω ⊗[ℚ] F) (φ : F →ₐ[ℚ] Ω) : e a φ = liftEquivRight ℚ Ω F Ω φ a :=
    Algebra.IsFiniteSplit.tensorProductEquivPi_apply a φ
  have hconj (a : Ω ⊗[ℚ] F) (φ : Φ) : evalSet Φ (complexConjBaseChangeLeft F Ω a) φ =
      e a (φ.val.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F)) := by
    rw [he, liftEquivRight_comp_complexConj]
    simp [evalSet]
  have hself (a : Ω ⊗[ℚ] F) (φ : Φ) : evalSet Φ a φ = e a φ := by
    rw [he]
    simp [evalSet]
  constructor
  · intro a b hab
    refine e.injective (funext fun φ ↦ ?_)
    by_cases hφ : φ ∈ Φ
    · simpa only [hself] using congrFun (congrArg Prod.fst hab) ⟨φ, hφ⟩
    · simpa only [hconj, comp_complexConj_comp_complexConj] using
        congrFun (congrArg Prod.snd hab) ⟨_, hΦ.comp_mem_iff.mpr hφ⟩
  · rintro ⟨u, v⟩
    refine ⟨e.symm fun φ ↦ if h : φ ∈ Φ then u ⟨φ, h⟩ else v ⟨_, hΦ.comp_mem_iff.mpr h⟩,
      Prod.ext (funext fun φ ↦ ?_) (funext fun φ ↦ ?_)⟩
    · dsimp only
      rw [hself, AlgEquiv.apply_symm_apply, dite_eq_left φ.property]
    · dsimp only
      rw [hconj, AlgEquiv.apply_symm_apply, dite_eq_right fun h ↦ hΦ.comp_mem_iff.mp h φ.property]
      exact congrArg v (Subtype.ext (comp_complexConj_comp_complexConj _))

omit [IsCMField F] in
variable (F Ω) in
/-- A field splitting the number field `F` receives `[F : ℚ]` embeddings of `F`. -/
private theorem natCard_algHom_eq_finrank : Nat.card (F →ₐ[ℚ] Ω) = Module.finrank ℚ F := by
  rw [Nat.card_congr (liftEquivRight ℚ Ω F Ω), Algebra.IsFiniteSplit.card_algHom_eq_finrank,
    Module.finrank_baseChange]

/-- **The number of factors.** If `Ω` splits the CM field `F`, a CM type of `F` with values in `Ω`
has `[F⁺ : ℚ]` elements, for `F⁺` the maximal totally real subfield of `F`. -/
theorem IsValuedCMType.natCard_eq_finrank_maximalRealSubfield (hΦ : IsValuedCMType Φ) :
    Nat.card Φ = Module.finrank ℚ (maximalRealSubfield F) := by
  have h := hΦ.two_mul_natCard
  rw [natCard_algHom_eq_finrank, ← Module.finrank_mul_finrank ℚ (maximalRealSubfield F) F,
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F] at h
  omega

/-- **The unitary similitude group over a field splitting `F`.** Let `Ω` be a field over which the
CM field `F` splits and let `Φ` be a CM type with values in `Ω`. Then
`(g, c) ↦ ((g_φ)_(φ ∈ Φ), c)` is an isomorphism `G(Ω) ≃ ∏_(φ ∈ Φ) GL_(2n)(Ω) × Ωˣ`. -/
def quasiSplitUnitarySimilitudeMatricesEquivPi (n : ℕ) (hΦ : IsValuedCMType Φ) :
    quasiSplitUnitarySimilitudeMatrices F n Ω ≃* (Φ → GL (Fin (n + n)) Ω) × Ωˣ :=
  (similitudeGroupOf.equivOfBijective (evalSet Φ) (ε := -1)
    complexConjBaseChangeLeft_involutive (evalSet_bijective hΦ)
    (isUnit_JAntidiag _) (by rw [JAntidiag_map, JAntidiag_transpose, neg_one_smul])).trans
  ((GeneralLinearGroup.piEquiv fun _ ↦ Ω).prodCongr (.refl _))

private theorem quasiSplitUnitarySimilitudeMatricesEquivPi_apply (hΦ : IsValuedCMType Φ)
    (p : quasiSplitUnitarySimilitudeMatrices F n Ω) :
    quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ p =
      (GeneralLinearGroup.piEquiv (fun _ ↦ Ω)
        (GeneralLinearGroup.map (evalSet Φ : Ω ⊗[ℚ] F →+* (Φ → Ω)) p.val.1), p.val.2) := by
  rw [quasiSplitUnitarySimilitudeMatricesEquivPi, MulEquiv.trans_apply,
    similitudeGroupOf.equivOfBijective_apply]
  -- `MulEquiv.prodCongr` acts on a pair componentwise
  rfl

/-- The coordinate of a unitary similitude at `φ ∈ Φ` is its component at `φ`. -/
@[simp]
theorem quasiSplitUnitarySimilitudeMatricesEquivPi_fst (hΦ : IsValuedCMType Φ)
    (p : quasiSplitUnitarySimilitudeMatrices F n Ω) (φ : Φ) :
    (quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ p).1 φ = embeddingComponent φ.val p.val.1 := by
  rw [quasiSplitUnitarySimilitudeMatricesEquivPi_apply]
  ext i j
  -- `GeneralLinearGroup.piEquiv` and `evalSet` are evaluated at the index `φ`
  rfl

/-- The last coordinate of a unitary similitude is its multiplier. -/
@[simp]
theorem quasiSplitUnitarySimilitudeMatricesEquivPi_snd (hΦ : IsValuedCMType Φ)
    (p : quasiSplitUnitarySimilitudeMatrices F n Ω) :
    (quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ p).2 = p.val.2 := by
  rw [quasiSplitUnitarySimilitudeMatricesEquivPi_apply]

/-- **The unitary group over a field splitting `F`.** Let `Ω` be a field over which the CM field `F`
splits and let `Φ` be a CM type with values in `Ω`. Then `g ↦ (g_φ)_(φ ∈ Φ)` is an isomorphism
`G⁰(Ω) ≃ ∏_(φ ∈ Φ) GL_(2n)(Ω)`. -/
def quasiSplitUnitaryMatricesEquivPi (n : ℕ) (hΦ : IsValuedCMType Φ) :
    quasiSplitUnitaryMatrices F n Ω ≃* (Φ → GL (Fin (n + n)) Ω) where
  toFun g φ := embeddingComponent φ.val g.val
  invFun g := ⟨((quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ).symm (g, 1)).val.1, by
    have h := ((quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ).symm (g, 1)).property
    have h₂ : ((quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ).symm (g, 1)).val.2 = 1 := by
      rw [← quasiSplitUnitarySimilitudeMatricesEquivPi_snd hΦ, MulEquiv.apply_symm_apply]
    rw [← Prod.mk.eta (p := Subtype.val _), h₂] at h
    exact mk_one_mem_quasiSplitUnitarySimilitudeMatrices_iff.mp h⟩
  left_inv g := by
    have h : quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ
        ⟨(g.val, 1), mk_one_mem_quasiSplitUnitarySimilitudeMatrices_iff.mpr g.property⟩ =
          (fun φ ↦ embeddingComponent φ.val g.val, 1) :=
      Prod.ext (funext fun φ ↦ by simp) (by simp)
    refine Subtype.ext ?_
    dsimp only
    rw [← h, MulEquiv.symm_apply_apply]
  right_inv g := funext fun φ ↦ by
    dsimp only
    rw [← quasiSplitUnitarySimilitudeMatricesEquivPi_fst hΦ, MulEquiv.apply_symm_apply]
  map_mul' g h := funext fun φ ↦ by simp

/-- The coordinate of a unitary matrix at `φ ∈ Φ` is its component at `φ`. -/
@[simp]
theorem quasiSplitUnitaryMatricesEquivPi_apply (hΦ : IsValuedCMType Φ)
    (g : quasiSplitUnitaryMatrices F n Ω) (φ : Φ) :
    quasiSplitUnitaryMatricesEquivPi n hΦ g φ = embeddingComponent φ.val g.val :=
  (rfl)

end Split

end TauCeti
