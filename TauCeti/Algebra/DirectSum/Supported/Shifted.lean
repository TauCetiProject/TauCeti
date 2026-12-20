/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.Supported

/-!
# Graded modules supported on a translated monoid

The shifted submodule is the sum of the pieces in a translate of an additive submonoid.
The grading, its decomposition and support inclusions do not require a degree function.

## Attribution

Adapted from `Mei/LinearAlgebra/GradedModule/Shifted/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original notice:
Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  arXiv:1411.1394v2, §3.
-/

public section

noncomputable section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

section Monoid

variable {Γ : Type*} [AddZeroClass Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)

/-- The submodule supported in the translate `p + P`. -/
def shiftedSubmodule : Submodule R M := ⨆ n : P, ℳ (p + n)

/-- The shifted submodule is the sum of its allowed homogeneous pieces. -/
theorem shiftedSubmodule_def :
    shiftedSubmodule ℳ P p = ⨆ n : P, ℳ (p + n) := (rfl)

/-- The support is the image of the monoid under translation by the base degree. -/
theorem shiftedSubmodule_eq_iSup_image :
    shiftedSubmodule ℳ P p = ⨆ q : (fun n => p + n) '' (P : Set Γ), ℳ q := by
  simp only [shiftedSubmodule_def, iSup_subtype, iSup_image, SetLike.mem_coe]

/-- Every allowed homogeneous piece lies in the shifted module. -/
theorem le_shiftedSubmodule {n : Γ} (hn : n ∈ P) : ℳ (p + n) ≤ shiftedSubmodule ℳ P p :=
  le_iSup (fun n : P => ℳ (p + n)) ⟨n, hn⟩

/-- The base homogeneous piece at degree `p` lies in the shifted module. -/
theorem le_shiftedSubmodule_zero : ℳ p ≤ shiftedSubmodule ℳ P p := by
  simpa only [add_zero] using le_shiftedSubmodule ℳ P p P.zero_mem

/-- Include an allowed homogeneous coefficient in the shifted module. -/
def shiftedInclusion (n : P) : ℳ (p + n) →ₗ[R] shiftedSubmodule ℳ P p :=
  Submodule.inclusion (le_shiftedSubmodule ℳ P p n.property)

@[simp]
theorem coe_shiftedInclusion (n : P) (x : ℳ (p + n)) :
    (shiftedInclusion ℳ P p n x : M) = x := (rfl)

/-- Relative degree `n` is ambient degree `p + n` in the shifted submodule. -/
def shiftedGrading (n : Γ) : Submodule R (shiftedSubmodule ℳ P p) :=
  (ℳ (p + n)).comap (shiftedSubmodule ℳ P p).subtype

/-- Each relative homogeneous piece is the inverse image of its ambient piece. -/
theorem shiftedGrading_def (n : Γ) :
    shiftedGrading ℳ P p n =
      (ℳ (p + n)).comap (shiftedSubmodule ℳ P p).subtype := (rfl)

/-- Relative homogeneity is ambient homogeneity after adding `p`. -/
@[simp]
theorem mem_shiftedGrading {n : Γ} {x : shiftedSubmodule ℳ P p} :
    x ∈ shiftedGrading ℳ P p n ↔ (x : M) ∈ ℳ (p + n) := (Iff.rfl)

/-- The shifted submodule is stable under every ambient homogeneous projection. -/
theorem shiftedSubmodule_isHomogeneous [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] :
    _root_.DirectSum.SetLike.IsHomogeneous ℳ (shiftedSubmodule ℳ P p) := by
  rw [shiftedSubmodule_eq_iSup_image]
  exact
    TauCeti.DirectSum.isHomogeneous_iSup ℳ ((fun n => p + n) '' (P : Set Γ))

/-- Relative homogeneous pieces outside the allowed monoid vanish. -/
@[simp]
theorem shiftedGrading_eq_bot [IsLeftCancelAdd Γ] [DecidableEq Γ]
    [_root_.DirectSum.Decomposition ℳ] {n : Γ} (hn : n ∉ P) :
    shiftedGrading ℳ P p n = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot R).mpr
  apply Subtype.ext
  have hmem : (x : M) ∈ ⨆ q : (fun m => p + m) '' (P : Set Γ), ℳ q := by
    rw [← shiftedSubmodule_eq_iSup_image]; exact x.property
  have hnot : p + n ∉ (fun m => p + m) '' (P : Set Γ) := by
    rintro ⟨m, hm, hmn⟩
    exact hn ((add_left_cancel hmn) ▸ hm)
  have hz := (TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero ℳ _).mp hmem (p + n) hnot
  simpa only [_root_.DirectSum.decompose_of_mem_same ℳ ((mem_shiftedGrading ℳ P p).mp hx),
    ZeroMemClass.coe_zero] using hz

end Monoid

section Decomposition

variable {Γ : Type*} [AddGroup Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)
  [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ]

/-- The ambient direct-sum decomposition induces the relative grading on `p + P`. -/
instance instDecompositionShiftedGrading :
    _root_.DirectSum.Decomposition (shiftedGrading ℳ P p) := by
  let 𝓝 := fun q => (ℳ q).comap (shiftedSubmodule ℳ P p).subtype
  letI : _root_.DirectSum.Decomposition 𝓝 := TauCeti.DirectSum.Decomposition.restrict ℳ 𝓝
    (shiftedSubmodule ℳ P p).subtype Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun q x => ⟨⟨_, shiftedSubmodule_isHomogeneous ℳ P p q x.property⟩, rfl⟩)
  apply _root_.DirectSum.IsInternal.chooseDecomposition
  rw [funext (shiftedGrading_def ℳ P p)]
  exact (_root_.DirectSum.Decomposition.isInternal 𝓝).comp_equiv (Equiv.addLeft p)

/-- Relative homogeneous projections agree with ambient projections. -/
@[simp]
theorem coe_decompose_shiftedGrading (x : shiftedSubmodule ℳ P p) (n : Γ) :
    ((_root_.DirectSum.decompose (shiftedGrading ℳ P p) x n : shiftedSubmodule ℳ P p) : M) =
      _root_.DirectSum.decompose ℳ (x : M) (p + n) :=
  _root_.DirectSum.map_decompose_shift (shiftedGrading ℳ P p) ℳ
    (shiftedSubmodule ℳ P p).subtype.toAddMonoidHom (fun n => p + n)
    (add_right_injective p) (fun _ _ hx => (mem_shiftedGrading ℳ P p).mp hx) n x

end Decomposition

section SupportInclusion

variable {Γ : Type*} [AddCommGroup Γ]
  (ℳ : Γ → Submodule R M) (P : AddSubmonoid Γ) (p : Γ)

/-- Containment of translates gives containment of their supported modules. -/
theorem shiftedSubmodule_le_of_sub_mem (q : Γ) (hpq : p - q ∈ P) :
    shiftedSubmodule ℳ P p ≤ shiftedSubmodule ℳ P q := by
  rw [shiftedSubmodule_def]
  refine iSup_le fun n => ?_
  have he : q + (p - q + n) = p + n := by abel
  simpa only [he] using le_shiftedSubmodule ℳ P q (P.add_mem hpq n.property)

/-- Include a smaller translated support without changing its ambient coefficients. -/
def shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ P) :
    shiftedSubmodule ℳ P p →ₗ[R] shiftedSubmodule ℳ P q :=
  Submodule.inclusion (shiftedSubmodule_le_of_sub_mem ℳ P p q hpq)

/-- The support inclusion is the identity on ambient coefficients. -/
@[simp]
theorem coe_shiftedSupportInclusion (q : Γ) (hpq : p - q ∈ P) (x : shiftedSubmodule ℳ P p) :
    (shiftedSupportInclusion ℳ P p q hpq x : M) = x := (rfl)

/-- The ambient components outside `p + P` vanish exactly on the shifted module. -/
theorem mem_shiftedSubmodule_iff [DecidableEq Γ] [_root_.DirectSum.Decomposition ℳ] {x : M} :
    x ∈ shiftedSubmodule ℳ P p ↔
      ∀ q, q - p ∉ P → (_root_.DirectSum.decompose ℳ x q : M) = 0 := by
  classical
  have h := TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero ℳ
    ((fun n => p + n) '' (P : Set Γ)) (x := x)
  simpa only [shiftedSubmodule_eq_iSup_image, Set.mem_image, SetLike.mem_coe,
    ← eq_sub_iff_add_eq', exists_eq_right] using h

end SupportInclusion

end TauCeti
