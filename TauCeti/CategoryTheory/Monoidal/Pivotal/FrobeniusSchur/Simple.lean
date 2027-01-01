/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Tensor.Pow
import TauCeti.CategoryTheory.Monoidal.Pivotal.SelfDuality

/-!
# Second Frobenius–Schur indicators of simple objects

For an object `V` with a right dual in a `k`-linear monoidal category, Frobenius reciprocity
identifies the invariant space `𝟙_ C ⟶ tensorPow V 2` with `Vᘁ ⟶ V`
(`TauCeti.homTensorPowTwoLinearEquiv`). Under this identification the operator `E_V^{(2)}` is
pivotal transposition `g ↦ φ_V⁻¹ ∘ gᘁ`
(`TauCeti.frobeniusSchurEnd_homTensorPowTwoLinearEquiv_symm`). So if the endomorphisms of `V`
are the scalars and transposition multiplies an isomorphism `V ≅ Vᘁ` by `c`, then `ν₂(V) = c`
(`TauCeti.frobeniusSchurIndicator_two_eq_of_pivotalTranspose`), over any commutative ring `k` and
without kernels. Such a scalar always exists and has square `1`, because transposition is an
involution. So a self-dual `V` with scalar endomorphisms has `ν₂(V)² = 1`
(`TauCeti.frobeniusSchurIndicator_two_sq_eq_one_of_bijective`), and `ν₂(V) = 1` or `ν₂(V) = -1`
when `k` has no zero divisors
(`TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_bijective`).

In a `k`-linear pivotal category with kernels, Schur's lemma controls this hom space whenever `V`
and `Vᘁ` are simple (which holds automatically for `Vᘁ` when `C` is abelian, by the instance
`TauCeti.simple_rightDual` of `TauCeti.CategoryTheory.Monoidal.Rigid.Simple`, which this file does
not import):

* If `V` is not isomorphic to `Vᘁ`, then `Vᘁ ⟶ V` is zero and `ν₂(V) = 0` over any commutative
  ring `k` (`TauCeti.frobeniusSchurIndicator_two_eq_zero_of_isEmpty_iso`).
* Over an algebraically closed field `k` (of any characteristic), if `V ≅ Vᘁ` and `V ⟶ V` is
  finite-dimensional, then `𝟙_ C ⟶ tensorPow V 2` is one-dimensional and `E_V^{(2)}` is an
  involution on it, so `ν₂(V) = 1` or `ν₂(V) = -1`
  (`TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso`).

Combining the two cases gives the Ng–Schauenburg trichotomy `ν₂(V) ∈ {1, 0, -1}`
(`TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_zero_or_eq_neg_one`) and the self-duality
criterion `ν₂(V) ≠ 0 ↔ Nonempty (V ≅ Vᘁ)` (`TauCeti.frobeniusSchurIndicator_two_ne_zero_iff`),
valid in arbitrary characteristic.

## Main declarations

* `TauCeti.frobeniusSchurEnd_homTensorPowTwoLinearEquiv_symm`: `E_V^{(2)}` is pivotal
  transposition on `Vᘁ ⟶ V`;
* `TauCeti.frobeniusSchurIndicator_two_eq_of_pivotalTranspose`: `ν₂(V)` is the scalar by
  which pivotal transposition multiplies an isomorphism `V ≅ Vᘁ`, when `V` has scalar
  endomorphisms;
* `TauCeti.frobeniusSchurIndicator_two_sq_eq_one_of_bijective` and
  `TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_bijective`: `ν₂(V)² = 1` when
  `V ≅ Vᘁ` and `V` has scalar endomorphisms, and `ν₂(V) = ±1` if `k` has no zero divisors;
* `TauCeti.frobeniusSchurIndicator_two_eq_zero_of_isEmpty_iso` and
  `TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso`: the non-self-dual
  and self-dual cases for `ν₂(V)`;
* `TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_zero_or_eq_neg_one`: the trichotomy
  `ν₂(V) = 1 ∨ ν₂(V) = 0 ∨ ν₂(V) = -1` for simple objects;
* `TauCeti.frobeniusSchurIndicator_two_ne_zero_iff` and
  `TauCeti.frobeniusSchurIndicator_two_eq_zero_iff`: `ν₂(V) ≠ 0` iff `V ≅ Vᘁ`.

## References

* S.-H. Ng, P. Schauenburg, *Higher Frobenius–Schur indicators for pivotal categories*, in
  *Hopf algebras and generalizations*, Contemp. Math. **441** (2007), 63–90, §§4–5
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

section Transpose

variable [RigidCategory C] [PivotalCategory C]

/-- Under Frobenius reciprocity `(𝟙_ C ⟶ tensorPow V 2) ≃ (Vᘁ ⟶ V)`, the operator `E_V^{(2)}` is
the pivotal transposition `g ↦ φ_V⁻¹ ∘ gᘁ`: it sends the cup of `g` to the cup of its
transpose. -/
theorem frobeniusSchurEnd_homTensorPowTwoLinearEquiv_symm (k : Type w) [Semiring k] [Linear k C]
    [MonoidalLinear k C] (V : C) (g : Vᘁ ⟶ V) :
    frobeniusSchurEnd k V 1 ((homTensorPowTwoLinearEquiv k V Vᘁ).symm g) =
      (homTensorPowTwoLinearEquiv k V Vᘁ).symm (gᘁ ≫ (pivotalIsoApp V).inv) := by
  rw [homTensorPowTwoLinearEquiv_symm_apply, homTensorPowTwoLinearEquiv_symm_apply,
    coe_frobeniusSchurEnd, frobeniusSchurRotate_def, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc, pivotalRotate_comp_whiskerLeft, pivotalRotate_coevaluation_comp_whiskerLeft,
    tensorPowSuccIso_succ_hom, tensorPowSuccIso_zero_hom]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  congr 2
  monoidal

/-- If an isomorphism `r : V ≅ Vᘁ` is multiplied by the scalar `c` under pivotal transposition
`f ↦ fᘁ ∘ φ_V`, and the endomorphisms of `V` are the scalars `k`, then `ν₂(V) = c`. Through
Frobenius reciprocity the indicator is the trace of the transposition on the line `Vᘁ ⟶ V`,
which multiplies `r⁻¹` by `c`, since `c² = 1`. -/
theorem frobeniusSchurIndicator_two_eq_of_pivotalTranspose {k : Type w} [CommRing k] [Linear k C]
    [MonoidalLinear k C] {V : C} (r : V ≅ Vᘁ) {c : k}
    (h : (pivotalIsoApp V).hom ≫ r.homᘁ = c • r.hom)
    (hV : Function.Bijective (algebraMap k (End V))) :
    frobeniusSchurIndicator k V 2 = c := by
  cases subsingleton_or_nontrivial k
  · exact Subsingleton.elim _ _
  let L := homTensorPowTwoLinearEquiv k V Vᘁ
  -- The transposition sends `r⁻¹` to `c • r⁻¹`, because `c * c` fixes `r`.
  have hr : r.invᘁ ≫ (pivotalIsoApp V).inv = c • r.inv := by
    have hc : (c * c) • r.hom = r.hom :=
      (PivotalCategory.pivotalIso (C := C)).mul_self_smul_eq_of_pivotalTranspose
        (by rw [pivotalIso_hom_app]; exact h)
    calc r.invᘁ ≫ (pivotalIsoApp V).inv =
        r.invᘁ ≫ (pivotalIsoApp V).inv ≫ ((c * c) • r.hom) ≫ r.inv := by simp [hc]
      _ = r.invᘁ ≫ (pivotalIsoApp V).inv ≫ (c • r.hom) ≫ (c • r.inv) := by simp [smul_smul]
      _ = (r.hom ≫ r.inv)ᘁ ≫ (c • r.inv) := by
          rw [← h, comp_rightAdjointMate]; simp
      _ = c • r.inv := by simp
  -- The module `Vᘁ ⟶ V` is free on `r⁻¹`, because `a ↦ a • 𝟙 V` is bijective.
  have hb : Function.Bijective (LinearMap.toSpanSingleton k (Vᘁ ⟶ V) r.inv) := by
    refine ⟨fun a b hab ↦ hV.injective <| End.ext ?_, fun g ↦ ?_⟩
    · simpa using congrArg (r.hom ≫ ·) (hab : a • r.inv = b • r.inv)
    · obtain ⟨a, ha⟩ := End.exists_smul_id_eq_of_surjective hV.surjective (r.hom ≫ g)
      exact ⟨a, by simpa using congrArg (r.inv ≫ ·) ha⟩
  obtain ⟨e, he⟩ : ∃ e : k ≃ₗ[k] (Vᘁ ⟶ V), ∀ a, e a = a • r.inv :=
    ⟨LinearEquiv.ofBijective _ hb, fun a ↦ by
      rw [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]⟩
  have hT : (L.trans e.symm).conj (frobeniusSchurEnd k V 1) = c • LinearMap.id := by
    ext
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply]
    rw [he, one_smul, frobeniusSchurEnd_homTensorPowTwoLinearEquiv_symm,
      LinearEquiv.apply_symm_apply, hr, ← he, LinearEquiv.symm_apply_apply]
    simp
  rw [frobeniusSchurIndicator_two, ← LinearMap.trace_conj' _ (L.trans e.symm), hT, map_smul,
    LinearMap.trace_id, Module.finrank_self]
  simp

/-- If `V ≅ Vᘁ` and the endomorphisms of `V` are the scalars `k`, then `ν₂(V)² = 1`: the
indicator is the scalar by which pivotal transposition, an involution, multiplies the
isomorphism. -/
theorem frobeniusSchurIndicator_two_sq_eq_one_of_bijective {k : Type w} [CommRing k]
    [Linear k C] [MonoidalLinear k C] {V : C} (e : V ≅ Vᘁ)
    (hV : Function.Bijective (algebraMap k (End V))) :
    frobeniusSchurIndicator k V 2 ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := e.exists_smul_hom_eq_of_surjective hV.2 ((pivotalIsoApp V).hom ≫ e.homᘁ)
  have hcc : (c * c) • e.hom = e.hom :=
    (PivotalCategory.pivotalIso (C := C)).mul_self_smul_eq_of_pivotalTranspose
      (by rw [pivotalIso_hom_app]; exact hc.symm)
  rw [frobeniusSchurIndicator_two_eq_of_pivotalTranspose e hc.symm hV, sq]
  exact hV.1 <| End.ext <| by simpa [mul_smul] using congrArg (· ≫ e.inv) hcc

/-- If `k` has no zero divisors, `V ≅ Vᘁ` and the endomorphisms of `V` are the scalars `k`, then
`ν₂(V) = 1` or `ν₂(V) = -1`. -/
theorem frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_bijective {k : Type w} [CommRing k]
    [NoZeroDivisors k] [Linear k C] [MonoidalLinear k C] {V : C} (e : V ≅ Vᘁ)
    (hV : Function.Bijective (algebraMap k (End V))) :
    frobeniusSchurIndicator k V 2 = 1 ∨ frobeniusSchurIndicator k V 2 = -1 :=
  sq_eq_one_iff.mp (frobeniusSchurIndicator_two_sq_eq_one_of_bijective e hV)

end Transpose

section Pivotal

variable [RigidCategory C] [PivotalCategory C] [HasKernels C]

/-- If `V` and `Vᘁ` are simple and `V` is not isomorphic to `Vᘁ`, then `ν₂(V) = 0`. -/
theorem frobeniusSchurIndicator_two_eq_zero_of_isEmpty_iso (k : Type w) [CommRing k] [Linear k C]
    [MonoidalLinear k C] (V : C) [Simple V] [Simple Vᘁ] (h : IsEmpty (V ≅ Vᘁ)) :
    frobeniusSchurIndicator k V 2 = 0 := by
  have : Subsingleton (Vᘁ ⟶ V) :=
    subsingleton_of_forall_eq 0 fun f ↦ by
      by_contra hf
      have : IsIso f := isIso_of_hom_simple hf
      exact h.false (asIso f).symm
  have : Subsingleton (𝟙_ C ⟶ tensorPow V 2) :=
    (homTensorPowTwoLinearEquiv k V Vᘁ).subsingleton
  rw [frobeniusSchurIndicator_two, Subsingleton.elim (frobeniusSchurEnd k V 1) 0, map_zero]

section IsAlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C]
variable (V : C) [Simple V] [FiniteDimensional k (V ⟶ V)]

/-- If `V` is simple with finite-dimensional endomorphisms over an algebraically closed field and
`V ≅ Vᘁ`, then `ν₂(V) = 1` or `ν₂(V) = -1`. -/
theorem frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso
    (h : Nonempty (V ≅ Vᘁ)) :
    frobeniusSchurIndicator k V 2 = 1 ∨ frobeniusSchurIndicator k V 2 = -1 := by
  obtain ⟨e⟩ := h
  have hV : Function.Bijective (algebraMap k (End V)) :=
    End.bijective_algebraMap_iff.2 ⟨fun f ↦ by
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.asHom
      exact ⟨c, End.ext (by rw [End.algebraMap_asHom, hc])⟩, Simple.not_isZero V⟩
  exact frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_bijective e hV

/-- **Ng–Schauenburg trichotomy**: for a simple object `V` (with `Vᘁ` simple and `V ⟶ V`
finite-dimensional over an algebraically closed field `k`), the second Frobenius–Schur indicator
takes values in `{1, 0, -1}`. -/
theorem frobeniusSchurIndicator_two_eq_one_or_eq_zero_or_eq_neg_one [Simple Vᘁ] :
    frobeniusSchurIndicator k V 2 = 1 ∨ frobeniusSchurIndicator k V 2 = 0 ∨
      frobeniusSchurIndicator k V 2 = -1 := by
  by_cases h : Nonempty (V ≅ Vᘁ)
  · rcases frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso k V h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl
      (frobeniusSchurIndicator_two_eq_zero_of_isEmpty_iso k V (not_nonempty_iff.mp h)))

/-- For a simple object `V` (with `Vᘁ` simple and `V ⟶ V` finite-dimensional over an algebraically
closed field `k`), `ν₂(V) ≠ 0` if and only if `V` is self-dual (`Nonempty (V ≅ Vᘁ)`). -/
theorem frobeniusSchurIndicator_two_ne_zero_iff [Simple Vᘁ] :
    frobeniusSchurIndicator k V 2 ≠ 0 ↔ Nonempty (V ≅ Vᘁ) := by
  refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
  · by_contra hemp
    exact hne (frobeniusSchurIndicator_two_eq_zero_of_isEmpty_iso k V (not_nonempty_iff.mp hemp))
  · rcases frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso k V h with h1 | h1 <;>
      simp [h1]

/-- For a simple object `V` (with `Vᘁ` simple and `V ⟶ V` finite-dimensional over an algebraically
closed field `k`), `ν₂(V) = 0` if and only if `V` is not isomorphic to `Vᘁ`. -/
theorem frobeniusSchurIndicator_two_eq_zero_iff [Simple Vᘁ] :
    frobeniusSchurIndicator k V 2 = 0 ↔ IsEmpty (V ≅ Vᘁ) := by
  rw [← not_iff_not, not_isEmpty_iff]
  exact frobeniusSchurIndicator_two_ne_zero_iff k V

end IsAlgClosed

end Pivotal

end TauCeti
