/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rotation
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Rotation of fusion spaces in terms of F-symbols

Let `S` be a split simple family with a fusion basis `φ` in a monoidal `R`-linear category, with
F-symbols `F`, and let `u` be the unit label. If `S a` is a right dual of `S a'` and `S c` one of
`S c'`, then `CategoryTheory.ExactPairing.rotate` maps `S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'`.
For the standard pairings its matrix in the fusion bases is a scalar multiple of

`∑ k, (F^{a'ab}_b)⁻¹[(c, i, k), (u, i₀, 0)] * (F^{a'cc'}_{a'})⁻¹[(u, k₀, 0), (b, k, m)]`,

with rows `i` and columns `m`.

Three rotations are the double right adjoint mate up to an explicit scalar, the quotient of the
values of the loops of the six labels involved
(`TauCeti.FusionBasis.rightMate_rightMate_eq_smul_rotate`). So the double dual functor on the
fusion spaces is computed by the F-symbols, without assuming a pivotal structure.

## Main definitions

* `TauCeti.PreFSymbols.rotation`: the matrix above.

## Main results

* `TauCeti.FusionBasis.rotate_basis`: the rotation of the basis vectors `φ^{ab→c}_i`.
* `TauCeti.FusionBasis.rightMate_rightMate_eq_smul_rotate`: the double mate of a morphism
  `S a ⊗ S b ⟶ S c` is a scalar multiple of its threefold rotation.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ExactPairing Module

universe w v u u'

namespace TauCeti

variable {R : Type w} [CommSemiring R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι}

/-- The matrix, up to a scalar, of the rotation from `S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'` in
the fusion bases. The indices `i₀` and `k₀` choose the basis vectors `φ^{a'a→u}` and `φ^{cc'→u}`. -/
def PreFSymbols.rotation (P : PreFSymbols R N) (a a' b c c' : ι) (i₀ : Fin (N.N a' a N.unit))
    (k₀ : Fin (N.N c c' N.unit)) : Matrix (Fin (N.N a b c)) (Fin (N.N b c' a')) R :=
  .of fun i m ↦ ∑ k : Fin (N.N a' c b),
    P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
      P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩

/-- The entries of `TauCeti.PreFSymbols.rotation`. -/
theorem PreFSymbols.rotation_apply (P : PreFSymbols R N) (a a' b c c' : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) (i : Fin (N.N a b c))
    (m : Fin (N.N b c' a')) :
    P.rotation a a' b c c' i₀ k₀ i m = ∑ k : Fin (N.N a' c b),
      P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
        P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ :=
  (rfl)

namespace FusionBasis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {S : ι → C} (φ : FusionBasis R S N)
variable [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)
variable [MonoidalPreadditive C] [MonoidalLinear R C]

omit [Fintype ι] in
/-- After the coevaluation `𝟙 ⟶ S a ⊗ S b`, the only nonzero member of the left family
`(S a ⊗ S b) ⊗ S c ⟶ S c` is the one through the unit. -/
private theorem coevaluation_whiskerRight_comp_left (a b c : ι) (k : Fin (N.N a b N.unit))
    (x : N.Left a b c c) :
    φ.coevaluation hS a b k ▷ S c ≫ φ.left a b c c x =
      (if x = ⟨N.unit, k, N.unitLeft c⟩ then (1 : R) else 0) • (λ_ (S c)).hom := by
  obtain ⟨e, k', j⟩ := x
  rw [left_mk, ← comp_whiskerRight_assoc]
  by_cases he : e = N.unit
  · subst he
    obtain rfl := Subsingleton.elim j (N.unitLeft c)
    rw [coevaluation_comp_basis, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      φ.basis_unitLeft, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    by_cases hk : k' = k <;> simp [hk]
  · rw [φ.tensorUnit_hom_eq_zero he (φ.coevaluation hS a b k ≫ φ.basis a b e k'),
      MonoidalPreadditive.zero_whiskerRight, zero_comp,
      ite_eq_right (by rintro ⟨⟩; exact he rfl), zero_smul]

/-- The composite of the coevaluation `𝟙 ⟶ S a' ⊗ S a` with a member of the right family is an
entry of an inverse F-matrix. -/
private theorem coevaluation_whiskerRight_comp_right (a a' b : ι) (i₀ : Fin (N.N a' a N.unit))
    (y : N.Right a' a b b) :
    (λ_ (S b)).inv ≫ φ.coevaluation hS a' a i₀ ▷ S b ≫ (α_ (S a') (S a) (S b)).hom ≫
      φ.right a' a b b y =
        (φ.fSymbols hS).Finv a' a b b y ⟨N.unit, i₀, N.unitLeft b⟩ • 𝟙 (S b) := by
  rw [φ.associator_comp_right_eq_fSymbols hS, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [Linear.comp_smul, coevaluation_whiskerRight_comp_left, Iso.inv_hom_id, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, comp_ite, comp_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The rotation of the fusion basis.** Suppose the coevaluation of the pairing of `S a'` with
`S a` is `r` times the dual of `φ^{a'a→u}_{i₀}`, and the evaluation of the pairing of `S c'` with
`S c` is `φ^{cc'→u}_{k₀}`. Then the matrix of the rotation in the fusion bases is `r` times
`TauCeti.PreFSymbols.rotation`. -/
theorem rotate_basis {a a' b c c' : ι} (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit))
    (pa : ExactPairing (S a') (S a)) (pc : ExactPairing (S c') (S c)) {r : R}
    (ha : η_ (S a') (S a) = r • φ.coevaluation hS a' a i₀)
    (hc : ε_ (S c') (S c) = φ.evaluation c' c k₀) (i : Fin (N.N a b c)) :
    rotate pa pc (φ.basis a b c i) =
      r • ∑ m, (φ.fSymbols hS).rotation a a' b c c' i₀ k₀ i m • φ.basis b c' a' m := by
  obtain ⟨ζ, hζ'⟩ : ∃ ζ : S b ⟶ S a' ⊗ S c, ζ = (λ_ (S b)).inv ≫
      φ.coevaluation hS a' a i₀ ▷ S b ≫ (α_ (S a') (S a) (S b)).hom ≫ S a' ◁ φ.basis a b c i :=
    ⟨_, rfl⟩
  have hζ (k : Fin (N.N a' c b)) : ζ ≫ φ.basis a' c b k =
      (φ.fSymbols hS).Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ • 𝟙 (S b) := by
    rw [← φ.coevaluation_whiskerRight_comp_right hS, right_mk]
    simp only [hζ', Category.assoc]
  have h : rotate pa pc (φ.basis a b c i) =
      r • (ζ ▷ S c' ≫ (α_ (S a') (S c) (S c')).hom ≫
        φ.right a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩) := by
    rw [rotate_eq, ha, hc, evaluation_def, right_mk, basis_unitRight,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [hζ']
    monoidal
  rw [h, φ.associator_comp_right_eq_fSymbols hS, Preadditive.comp_sum]
  congr 1
  have hx (x : N.Left a' c c' a') : ζ ▷ S c' ≫ φ.left a' c c' a' x =
      (ζ ≫ φ.basis a' c x.1 x.2.1) ▷ S c' ≫ φ.basis x.1 c' a' x.2.2 := by
    obtain ⟨e, k, m⟩ := x
    rw [left_mk, comp_whiskerRight, Category.assoc]
  simp only [Linear.comp_smul, hx]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b, Fintype.sum_prod_type, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hζ, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, PreFSymbols.rotation_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  · intro e _ he
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hS.homOrthogonal.eq_zero he.symm (ζ ≫ _), MonoidalPreadditive.zero_whiskerRight, zero_comp,
      smul_zero]
  · simp

section DoubleMate

omit [Fintype ι] [DecidableEq ι] in
include φ hS in
/-- Closing up scalars: if `g ≫ f` and the composite of the rotations of `g` and `f` are scalars
`r` and `r'`, then `r` and `r'` differ by the quotient of the values of the loops. -/
private theorem mul_eq_mul_of_corotate_comp_rotate {X X' Y Z Z' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X) (pZ : ExactPairing Z Z') (pZ' : ExactPairing Z' Z) {x z r r' : R}
    (hx : η_ X X' ≫ ε_ X' X = x • 𝟙 (𝟙_ C)) (hz : η_ Z Z' ≫ ε_ Z' Z = z • 𝟙 (𝟙_ C))
    {g : Z ⟶ X ⊗ Y} {f : X ⊗ Y ⟶ Z} (hr : g ≫ f = r • 𝟙 Z)
    (hr' : corotate pX pZ g ≫ rotate pX' pZ' f = r' • 𝟙 X') : r' * x = r * z := by
  have h := coevaluation_comp_corotate_comp_rotate_evaluation pX pX' pZ pZ' g f
  rw [hr, hr', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, hx, hz, smul_smul, smul_smul] at h
  refine (hS.bijective_algebraMap N.unit).1 (End.ext ?_)
  rw [End.algebraMap_asHom, End.algebraMap_asHom]
  have h' := congrArg (fun t ↦ φ.unitIso.inv ≫ t ≫ φ.unitIso.hom) h
  simpa [Linear.smul_comp, Linear.comp_smul] using h'

omit [Fintype ι] [DecidableEq ι] in
include φ hS in
/-- **The double mate is a threefold rotation**, up to a scalar. Let `S a'`, `S b'` and `S c'` be
two-sided duals of `S a`, `S b` and `S c`, and let the loops of the six labels have the values
`s⁻¹`. Then the double right adjoint mate of `f : S a ⊗ S b ⟶ S c`, for the tensor product pairings
of `S a ⊗ S b` with `S b' ⊗ S a'` and back, is `(s_{a'} s_{b'} s_c) / (s_a s_b s_{c'})` times the
threefold rotation of `f`. -/
theorem rightMate_rightMate_eq_smul_rotate {a a' b b' c c' : ι}
    (pa : ExactPairing (S a) (S a')) (pa' : ExactPairing (S a') (S a))
    (pb : ExactPairing (S b) (S b')) (pb' : ExactPairing (S b') (S b))
    (pc : ExactPairing (S c) (S c')) (pc' : ExactPairing (S c') (S c))
    {sa sa' sb sb' sc sc' : Rˣ}
    (ha : η_ (S a) (S a') ≫ ε_ (S a') (S a) = (↑sa⁻¹ : R) • 𝟙 (𝟙_ C))
    (ha' : η_ (S a') (S a) ≫ ε_ (S a) (S a') = (↑sa'⁻¹ : R) • 𝟙 (𝟙_ C))
    (hb : η_ (S b) (S b') ≫ ε_ (S b') (S b) = (↑sb⁻¹ : R) • 𝟙 (𝟙_ C))
    (hb' : η_ (S b') (S b) ≫ ε_ (S b) (S b') = (↑sb'⁻¹ : R) • 𝟙 (𝟙_ C))
    (hc : η_ (S c) (S c') ≫ ε_ (S c') (S c) = (↑sc⁻¹ : R) • 𝟙 (𝟙_ C))
    (hc' : η_ (S c') (S c) ≫ ε_ (S c) (S c') = (↑sc'⁻¹ : R) • 𝟙 (𝟙_ C))
    (f : S a ⊗ S b ⟶ S c) :
    rightMate pc' (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b))
        (rightMate (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) pc f) =
      (↑(sa' * sb' * sc * (sa * sb * sc')⁻¹) : R) •
        rotate pc pb (rotate pb' pa (rotate pa' pc' f)) := by
  -- It is enough to compose with the double mates of the morphisms `g : S c ⟶ S a ⊗ S b`.
  refine hS.homTo_ext c fun h ↦ ?_
  obtain ⟨g, rfl⟩ : ∃ g : S c ⟶ S a ⊗ S b,
      rightMate (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b)) pc'
        (rightMate pc (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) g) = h :=
    ⟨leftMate (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) pc
      (leftMate pc' (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b)) h), by
        rw [rightMate_leftMate, rightMate_leftMate]⟩
  have hsc (e : ι) (t : S e ⟶ S e) : ∃ r : R, r • 𝟙 (S e) = t :=
    End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap e).2 t
  obtain ⟨r, hr⟩ := hsc _ (g ≫ f)
  -- On the left the double mate preserves the scalar `g ≫ f`; on the right each rotation
  -- multiplies it by a quotient of loops.
  rw [← comp_rightMate, ← comp_rightMate, ← hr, rightMate_smul, rightMate_smul,
    rightMate_id, rightMate_id,
    ← corotate_corotate_corotate_eq_rightMate_rightMate pa pb pc pa' pb' pc', Linear.comp_smul]
  obtain ⟨r₁, hr₁⟩ := hsc _ (corotate pa pc g ≫ rotate pa' pc' f)
  obtain ⟨r₂, hr₂⟩ := hsc _ (corotate pb pa' (corotate pa pc g) ≫
    rotate pb' pa (rotate pa' pc' f))
  obtain ⟨r₃, hr₃⟩ := hsc _ (corotate pc' pb' (corotate pb pa' (corotate pa pc g)) ≫
    rotate pc pb (rotate pb' pa (rotate pa' pc' f)))
  have h₁ := φ.mul_eq_mul_of_corotate_comp_rotate hS pa pa' pc pc' ha hc hr.symm hr₁.symm
  have h₂ := φ.mul_eq_mul_of_corotate_comp_rotate hS pb pb' pa' pa hb ha' hr₁.symm hr₂.symm
  have h₃ := φ.mul_eq_mul_of_corotate_comp_rotate hS pc' pc pb' pb hc' hb' hr₂.symm hr₃.symm
  rw [← hr₃, smul_smul]
  congr 1
  rw [Units.mul_inv_eq_iff_eq_mul] at h₁ h₂ h₃
  rw [h₃, h₂, h₁]
  simp only [mul_inv, Units.val_mul]
  calc
    r = (sa * ↑sa⁻¹) * (sa' * ↑sa'⁻¹) * (sb * ↑sb⁻¹) * (sb' * ↑sb'⁻¹) * (sc * ↑sc⁻¹) *
        (sc' * ↑sc'⁻¹) * r := by simp
    _ = _ := by ring

end DoubleMate

end FusionBasis

end TauCeti
