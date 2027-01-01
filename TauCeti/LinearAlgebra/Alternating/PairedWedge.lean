/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Data.Fin.SuccAbove
import TauCeti.LinearAlgebra.Alternating.Alternatization

/-!
# The paired wedge of alternating maps

For a bilinear pairing `μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃`, the paired wedge
`AlternatingMap.pairedWedge μ φ ψ` of alternating maps `φ` in `k` arguments with values in `F₁`
and `ψ` in `l` arguments with values in `F₂` is the alternating map in `k + l` arguments
`(φ ∧ ψ)(v) = ∑ σ, sign σ • μ (φ (v σ₁, …, v σₖ)) (ψ (v σₖ₊₁, …, v σₖ₊ₗ))`,
the sum running over the `(k, l)`-shuffles `σ`. It is Mathlib's `AlternatingMap.domCoprod`
followed by `μ`, so no factorials are divided out and the scalars form any commutative semiring
(the value modules are additive groups, as for `AlternatingMap.domCoprod`). With `μ` the
multiplication of a commutative ring, it is the wedge product of forms; with `μ` a pairing of
modules over a Lie algebra that acts on it by derivations, it is the cup product of
Chevalley–Eilenberg cochains.

The main result is that the interior product is an antiderivation of degree `-1`
(`AlternatingMap.curryLeft_pairedWedge`):
`ι_x (φ ∧ ψ) = ι_x φ ∧ ψ + (-1) ^ (k + 1) • φ ∧ ι_x ψ` for a `(k + 1)`-form `φ`.
It holds over every commutative semiring, with no torsion hypothesis. The proof first treats
alternatizations, where the paired wedge is the alternatization of the paired product
(`AlternatingMap.pairedWedge_alternatization`, from Mathlib's
`MultilinearMap.domCoprod_alternatization`) and the interior product of an alternatization is the
alternatization of the signed insertions (`MultilinearMap.curryLeft_alternatization`). On a
projective (in particular, free) module every alternating map is an alternatization
(`MultilinearMap.alternatization_surjective`); the general case follows by pulling back along the
linear map from the free module on the arguments (`AlternatingMap.pairedWedge_compLinearMap`).

Paired wedges with a `0`-form multiply by its value
(`AlternatingMap.pairedWedge_fin_zero_left`, `AlternatingMap.pairedWedge_fin_zero_right`), as there
is a single shuffle when one of the two blocks is empty (`Equiv.Perm.subsingleton_modSumCongr`).
Linear maps on the values pass through the pairing
(`AlternatingMap.pairedWedge_compAlternatingMap`, `LinearMap.compAlternatingMap_pairedWedge`).

The continuous real counterpart with the same normalization is
`ContinuousAlternatingMap.pairedWedge`, which divides the full alternatization by `k! l!`; its
underlying alternating map is this paired wedge
(`ContinuousAlternatingMap.pairedWedge_toAlternatingMap_eq_pairedWedge`), because alternatizing the
paired product of two alternating maps counts each shuffle `k! l!` times
(`AlternatingMap.alternatization_domCoprod_eq_smul_pairedWedge`).

## References

* N. Bourbaki, *Algebra I*, Chapter III, §11.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Lemma 14.13.
-/

public section

open TensorProduct Equiv

variable {R E F₁ F₂ F₃ : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₂] [Module R F₂] [AddCommGroup F₃] [Module R F₃]

/-- If one of the two blocks is empty, every permutation of the indices preserves the blocks, so
there is a single shuffle. -/
theorem Equiv.Perm.subsingleton_modSumCongr {α β : Type*} (h : IsEmpty α ∨ IsEmpty β) :
    Subsingleton (Perm.ModSumCongr α β) := by
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun σ τ ↦
    Quotient.sound <| QuotientGroup.leftRel_apply.mpr ?_⟩
  rcases h with h | h
  · refine ⟨(1, (Equiv.emptySum α β).permCongr (σ⁻¹ * τ)), ?_⟩
    ext x
    rcases x with i | i
    · exact isEmptyElim i
    · simp only [Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inr, Equiv.permCongr_apply]
      rcases hx : (σ⁻¹ * τ) (Sum.inr i) with j | j
      · exact isEmptyElim j
      · simp [hx]
  · refine ⟨((Equiv.sumEmpty α β).permCongr (σ⁻¹ * τ), 1), ?_⟩
    ext x
    rcases x with i | i
    · simp only [Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inl, Equiv.permCongr_apply]
      rcases hx : (σ⁻¹ * τ) (Sum.inl i) with j | j
      · simp [hx]
      · exact isEmptyElim j
    · exact isEmptyElim i

namespace AlternatingMap

/-- The paired wedge `φ ∧ ψ` of alternating maps along a bilinear pairing `μ`, as a bilinear map:
the shuffle product `AlternatingMap.domCoprod` followed by `μ`, with the arguments indexed by
`Fin (k + l)`. -/
noncomputable def pairedWedge (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ} :
    (E [⋀^Fin k]→ₗ[R] F₁) →ₗ[R] (E [⋀^Fin l]→ₗ[R] F₂) →ₗ[R] E [⋀^Fin (k + l)]→ₗ[R] F₃ :=
  (TensorProduct.mk R _ _).compr₂
    (LinearMap.compAlternatingMapₗ R (TensorProduct.lift μ) ∘ₗ
      (domDomCongrₗ R finSumFinEquiv).toLinearMap ∘ₗ domCoprod')

/-- The paired wedge is `AlternatingMap.domCoprod` followed by the pairing. -/
theorem pairedWedge_def (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ} (φ : E [⋀^Fin k]→ₗ[R] F₁)
    (ψ : E [⋀^Fin l]→ₗ[R] F₂) :
    pairedWedge μ φ ψ =
      (TensorProduct.lift μ).compAlternatingMap ((φ.domCoprod ψ).domDomCongr finSumFinEquiv) :=
  (rfl)

/-- Pullback of the arguments and coefficient maps on the two factors, treated together: both act
on each shuffle summand separately. -/
private theorem pairedWedge_compAlternatingMap_compLinearMap {E' F₁' F₂' : Type*}
    [AddCommMonoid E'] [Module R E'] [AddCommGroup F₁'] [Module R F₁'] [AddCommGroup F₂']
    [Module R F₂'] (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) (f : F₁' →ₗ[R] F₁) (g : F₂' →ₗ[R] F₂) {k l : ℕ}
    (φ : E [⋀^Fin k]→ₗ[R] F₁') (ψ : E [⋀^Fin l]→ₗ[R] F₂') (h : E' →ₗ[R] E) :
    pairedWedge μ (f.compAlternatingMap (φ.compLinearMap h))
        (g.compAlternatingMap (ψ.compLinearMap h)) =
      (pairedWedge (μ.compl₁₂ f g) φ ψ).compLinearMap h := by
  ext v
  simp only [pairedWedge_def, compLinearMap_apply, LinearMap.compAlternatingMap_apply,
    domDomCongr_apply, domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ => ?_
  simp [domCoprod.summand_mk'']

/-- Pulling back along a linear map commutes with the paired wedge. -/
@[simp]
theorem pairedWedge_compLinearMap {E' : Type*} [AddCommMonoid E'] [Module R E']
    (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ} (φ : E [⋀^Fin k]→ₗ[R] F₁) (ψ : E [⋀^Fin l]→ₗ[R] F₂)
    (h : E' →ₗ[R] E) :
    (pairedWedge μ φ ψ).compLinearMap h =
      pairedWedge μ (φ.compLinearMap h) (ψ.compLinearMap h) := by
  have hφ : LinearMap.id.compAlternatingMap (φ.compLinearMap h) = φ.compLinearMap h := by
    ext; simp
  have hψ : LinearMap.id.compAlternatingMap (ψ.compLinearMap h) = ψ.compLinearMap h := by
    ext; simp
  rw [← hφ, ← hψ, pairedWedge_compAlternatingMap_compLinearMap, LinearMap.compl₁₂_id_id]

/-- Coefficient maps applied to the two factors of a paired wedge are absorbed into the pairing. -/
@[simp]
theorem pairedWedge_compAlternatingMap {F₁' F₂' : Type*} [AddCommGroup F₁'] [Module R F₁']
    [AddCommGroup F₂'] [Module R F₂'] (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) (f : F₁' →ₗ[R] F₁)
    (g : F₂' →ₗ[R] F₂) {k l : ℕ} (φ : E [⋀^Fin k]→ₗ[R] F₁') (ψ : E [⋀^Fin l]→ₗ[R] F₂') :
    pairedWedge μ (f.compAlternatingMap φ) (g.compAlternatingMap ψ) =
      pairedWedge (μ.compl₁₂ f g) φ ψ := by
  simpa only [compLinearMap_id] using
    pairedWedge_compAlternatingMap_compLinearMap μ f g φ ψ .id

/-- A coefficient map applied to a paired wedge is absorbed into the pairing. -/
@[simp]
theorem _root_.LinearMap.compAlternatingMap_pairedWedge {F₃' : Type*} [AddCommGroup F₃']
    [Module R F₃'] (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) (f : F₃ →ₗ[R] F₃') {k l : ℕ}
    (φ : E [⋀^Fin k]→ₗ[R] F₁) (ψ : E [⋀^Fin l]→ₗ[R] F₂) :
    f.compAlternatingMap (pairedWedge μ φ ψ) = pairedWedge (μ.compr₂ f) φ ψ := by
  ext v
  simp [pairedWedge_def, TensorProduct.lift_compr₂]

/-- The paired wedge with a `0`-form `ψ` pairs the values of `φ` with the value of `ψ`. -/
theorem pairedWedge_fin_zero_right (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k : ℕ}
    (φ : E [⋀^Fin k]→ₗ[R] F₁) (ψ : E [⋀^Fin 0]→ₗ[R] F₂) :
    pairedWedge μ φ ψ = (μ.flip (ψ ![])).compAlternatingMap φ := by
  have := Perm.subsingleton_modSumCongr (α := Fin k) (β := Fin 0) (.inr inferInstance)
  ext v
  simp only [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply,
    domCoprod_apply, _root_.sum_apply]
  refine (congrArg (lift μ) (Fintype.sum_subsingleton _ (Quotient.mk'' 1))).trans ?_
  simp [domCoprod.summand_mk'', Subsingleton.elim (fun _ ↦ _ : Fin 0 → E) ![]]
  -- `finSumFinEquiv (Sum.inl i) = Fin.castAdd 0 i` is `i` itself, as `k + 0` reduces to `k`.
  rfl

/-- The paired wedge of a `0`-form `φ` with `ψ` pairs the value of `φ` with the values of `ψ`,
after identifying `0 + l` with `l`. -/
theorem pairedWedge_fin_zero_left (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {l : ℕ}
    (φ : E [⋀^Fin 0]→ₗ[R] F₁) (ψ : E [⋀^Fin l]→ₗ[R] F₂) :
    pairedWedge μ φ ψ =
      ((μ (φ ![])).compAlternatingMap ψ).domDomCongr (finCongr (zero_add l).symm) := by
  have := Perm.subsingleton_modSumCongr (α := Fin 0) (β := Fin l) (.inl inferInstance)
  ext v
  simp only [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply,
    domCoprod_apply, _root_.sum_apply]
  refine (congrArg (lift μ) (Fintype.sum_subsingleton _ (Quotient.mk'' 1))).trans ?_
  simp [domCoprod.summand_mk'', Subsingleton.elim (fun _ ↦ _ : Fin 0 → E) ![],
    Function.comp_def]

/-- The interior product of a paired wedge with a `0`-form `ψ` is that of `φ`, wedged with `ψ`. -/
theorem curryLeft_pairedWedge_fin_zero_right (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k : ℕ}
    (φ : E [⋀^Fin (k + 1)]→ₗ[R] F₁) (ψ : E [⋀^Fin 0]→ₗ[R] F₂) (x : E) :
    (pairedWedge μ φ ψ).curryLeft x = pairedWedge μ (φ.curryLeft x) ψ := by
  ext v
  simp [pairedWedge_fin_zero_right]

/-- The interior product of a paired wedge of a `0`-form `φ` with `ψ` is `φ` wedged with the
interior product of `ψ`. -/
theorem curryLeft_pairedWedge_fin_zero_left (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {l : ℕ}
    (φ : E [⋀^Fin 0]→ₗ[R] F₁) (ψ : E [⋀^Fin (l + 1)]→ₗ[R] F₂) (x : E) :
    (pairedWedge μ φ ψ).curryLeft x = pairedWedge μ φ (ψ.curryLeft x) := by
  ext v
  simp only [pairedWedge_fin_zero_left, curryLeft_apply_apply, domDomCongr_apply,
    LinearMap.compAlternatingMap_apply]
  congr 2
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.cast_succ_eq]

open MultilinearMap

/-- The paired wedge of two alternatizations is the alternatization of the paired product. -/
theorem pairedWedge_alternatization (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ}
    (f : (Fin k → E) →ₘₗ[R] F₁) (g : (Fin l → E) →ₘₗ[R] F₂) :
    pairedWedge μ (alternatization f) (alternatization g) =
      alternatization ((TensorProduct.lift μ).compMultilinearMap
        ((f.domCoprod g).domDomCongr finSumFinEquiv)) := by
  rw [pairedWedge_def, ← domCoprod_alternatization,
    LinearMap.compMultilinearMap_alternatization, alternatization_domDomCongr]

/-- Alternatizing the paired product of two alternating maps gives `k! l!` times their paired
wedge: each shuffle is counted once for every permutation within the two blocks. -/
theorem alternatization_domCoprod_eq_smul_pairedWedge (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ}
    (φ : E [⋀^Fin k]→ₗ[R] F₁) (ψ : E [⋀^Fin l]→ₗ[R] F₂) :
    alternatization ((TensorProduct.lift μ).compMultilinearMap
        (((φ : (Fin k → E) →ₘₗ[R] F₁).domCoprod (ψ : (Fin l → E) →ₘₗ[R] F₂)).domDomCongr
          finSumFinEquiv)) =
      (k.factorial * l.factorial) • pairedWedge μ φ ψ := by
  rw [LinearMap.compMultilinearMap_alternatization, alternatization_domDomCongr,
    domCoprod_alternatization_eq, Fintype.card_fin, Fintype.card_fin, domDomCongr_smul,
    LinearMap.compAlternatingMap_smul, pairedWedge_def]

/-- The antiderivation rule `AlternatingMap.curryLeft_pairedWedge` for alternatizations. -/
private theorem curryLeft_pairedWedge_alternatization (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ}
    (f : (Fin (k + 1) → E) →ₘₗ[R] F₁) (g : (Fin (l + 1) → E) →ₘₗ[R] F₂) (x : E) :
    (pairedWedge μ (alternatization f) (alternatization g)).curryLeft x =
      (pairedWedge μ ((alternatization f).curryLeft x) (alternatization g)).domDomCongr
          (finCongr (by omega : k + (l + 1) = k + 1 + l)) +
        (-1 : ℤ) ^ (k + 1) •
          pairedWedge μ (alternatization f) ((alternatization g).curryLeft x) := by
  rw [curryLeft_alternatization, curryLeft_alternatization, pairedWedge_alternatization,
    pairedWedge_alternatization, pairedWedge_alternatization, curryLeft_alternatization,
    ← alternatization_domDomCongr, ← map_zsmul, ← map_add]
  congr 1
  ext u
  have hsplit (h : Fin (k + 1 + l + 1) → F₃) :
      ∑ j, h j = ∑ i : Fin (k + 1), h (Fin.castAdd (l + 1) i) +
        ∑ i : Fin (l + 1), h (Fin.natAdd (k + 1) i) :=
    Fin.sum_univ_add (a := k + 1) (b := l + 1) h
  simp only [_root_.sum_apply, _root_.smul_apply, curryMid_apply_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    lift.tmul, _root_.add_apply]
  -- Split the insertion positions into those in the first block and those in the second.
  refine (hsplit _).trans ?_
  simp only [Fin.insertNth_castAdd_comp_castAdd, Fin.insertNth_castAdd_apply_natAdd,
    Fin.insertNth_natAdd_apply_castAdd, Fin.insertNth_natAdd_comp_natAdd]
  simp only [_root_.map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_smul]
  -- The two sides now differ only in reindexing `u` by `Fin.cast` on the left and by `finCongr`
  -- on the right, along the same equality of degrees; `finCongr_apply` holds by definition.
  rfl

/-- **The interior product is an antiderivation** of the paired wedge:
`ι_x (φ ∧ ψ) = ι_x φ ∧ ψ + (-1) ^ (k + 1) • φ ∧ ι_x ψ` for a `(k + 1)`-form `φ`, the first term
reindexed from `k + (l + 1)` to `k + 1 + l` arguments. -/
theorem curryLeft_pairedWedge (μ : F₁ →ₗ[R] F₂ →ₗ[R] F₃) {k l : ℕ}
    (φ : E [⋀^Fin (k + 1)]→ₗ[R] F₁) (ψ : E [⋀^Fin (l + 1)]→ₗ[R] F₂) (x : E) :
    (pairedWedge μ φ ψ).curryLeft x =
      (pairedWedge μ (φ.curryLeft x) ψ).domDomCongr
          (finCongr (by omega : k + (l + 1) = k + 1 + l)) +
        (-1 : ℤ) ^ (k + 1) • pairedWedge μ φ (ψ.curryLeft x) := by
  classical
  ext w
  -- Pull back along the map from the free module sending its standard basis to `x, w`, on which
  -- both `φ` and `ψ` become alternatizations.
  let u : Fin (k + 1 + l + 1) → E := Fin.cons x w
  let h : (Fin (k + 1 + l + 1) → R) →ₗ[R] E := Fintype.linearCombination R u
  let e := Pi.basisFun R (Fin (k + 1 + l + 1))
  have he (i) : h (e i) = u i := by
    simp [h, e, Fintype.linearCombination_apply_single]
  obtain ⟨f, hf⟩ := alternatization_surjective (φ.compLinearMap h)
  obtain ⟨g, hg⟩ := alternatization_surjective (ψ.compLinearMap h)
  have key := congr(($(curryLeft_pairedWedge_alternatization μ f g (e 0))) (Fin.tail e))
  rw [hf, hg, ← pairedWedge_compLinearMap, curryLeft_compLinearMap, curryLeft_compLinearMap,
    curryLeft_compLinearMap, ← pairedWedge_compLinearMap, ← pairedWedge_compLinearMap] at key
  simpa [he, u, Fin.tail, Function.comp_def, -pairedWedge_compLinearMap] using key

end AlternatingMap
