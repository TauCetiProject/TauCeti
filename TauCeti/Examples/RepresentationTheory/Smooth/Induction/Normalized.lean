/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar

/-!
# Examples of normalized parabolic induction for `GL m F`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `r` be a unit of
the coefficient ring with `r² = q`.

* For `GL₂(F)` and characters `χ₁`, `χ₂` of `Fˣ`, the vectors of the normalized induction of
  `χ₁ ⊗ χ₂` from the upper triangular subgroup satisfy
  `f ((a b; 0 d) g) = χ₁(a) χ₂(d) |a / d|^{1/2} f(g)`.
* If the parabolic subgroup is the whole group, normalized induction is the identity: `i_G^G σ ≅ σ`.
* The trivial representation of `GL m F` embeds in the normalized induction of `δ_P^{-1/2}`, as the
  constant functions.
-/

public section

open CategoryTheory Matrix Representation ValuativeRel

namespace TauCeti.SmoothRep

variable {A : Type} [CommRing A] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **The principal series of `GL₂(F)`.** Let `χ` be the character `diag(a, d) ↦ χ₁(a) χ₂(d)` of the
diagonal matrices. A vector `f` of its normalized induction satisfies
`f ((a b; 0 d) g) = χ₁(a) χ₂(d) |a / d|^{1/2} f(g)`. Here `|a / d| = q ^ (v(d) - v(a))`, so its
square root is `r ^ (v(d) - v(a))`. -/
example (r : Aˣ) (χ₁ χ₂ : Fˣ →* Aˣ) {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ}
    (hχ : IsSmoothCharacter χ)
    (h : ∀ (t : leviSubgroup (id : Fin 2 → Fin 2) F) (a d : Fˣ), (t : GL (Fin 2) F).val 0 0 = a →
      (t : GL (Fin 2) F).val 1 1 = d → χ t = χ₁ a * χ₂ d)
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} A id r).obj
      ((twist χ hχ).obj (of (trivial A _ A)))).obj)
    (p : upperTriangularGroup (Fin 2) F) (a d : Fˣ) (ha : (p : GL (Fin 2) F).val 0 0 = a)
    (hd : (p : GL (Fin 2) F).val 1 1 = d) (g : GL (Fin 2) F) :
    f.val.val (p * g) = (χ₁ a * χ₂ d) •
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) • f.val.val g := by
  let p' : blockTriangularGroup F (id : Fin 2 → Fin 2) :=
    Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p
  have hδ : blockModulusChar F id r p' =
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) := by
    have hs : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun x ↦ x.fst < x.snd) = {(0, 1)} := by
      decide
    have h₀ : UpperTriangularGroup.diag p 0 = a := Units.ext (by simp [ha])
    have h₁ : UpperTriangularGroup.diag p 1 = d := Units.ext (by simp [hd])
    rw [Units.blockModulusChar_id, borelModulusChar_apply, hs, Finset.prod_singleton, h₀, h₁]
    simp [_root_.zpow_sub, mul_comm]
  have hχp : χ (leviProjection id F p') = χ₁ a * χ₂ d :=
    h _ a d (by simp [p', ha]) (by simp [p', hd])
  have h₁ := normalizedParabolicIndGL_obj_apply_mul.{0, 0, 0, 0} r _ f p' g
  have h₂ := twist_obj_obj_ρ_apply χ hχ (of (trivial A _ A)) (leviProjection id F p') (f.val.val g)
  rw [hχp] at h₂
  exact h₁.trans ((congrArg₂ (fun (s : Aˣ) (y : A) ↦ s • y) hδ h₂).trans
    (smul_comm (α := A) _ _ _))

variable {m : Type} [Fintype m] [DecidableEq m] {α : Type*} [LinearOrder α]

/-- **Normalized induction from the whole group is the identity.** If the ranking `b` is constant,
every matrix is block diagonal, and evaluation at `1` is an isomorphism `i_G^G σ ≅ σ`. -/
example {b : m → α} (hb : ∀ i j, b i = b j) (r : Aˣ) (W : SmoothRep.{0} A (leviSubgroup b F)) :
    leviSubgroup b F = ⊤ ∧
    ∃ e : ((normalizedParabolicIndGL.{0, 0, 0, 0} A b r).obj W).obj ≃ₗ[A] W.obj,
      (∀ f, e f = f.val.val 1) ∧ ∀ (t : leviSubgroup b F) f,
        e (((normalizedParabolicIndGL.{0, 0, 0, 0} A b r).obj W).obj.ρ t f) =
          W.obj.ρ t (e f) := by
  have hL : leviSubgroup b F = ⊤ :=
    top_unique fun g _ ↦ (mem_leviSubgroup b).2 fun i j hij ↦ (hij (hb i j)).elim
  -- The unipotent radical is trivial, so the modulus character is trivial.
  have hδ (p : blockTriangularGroup F b) : blockModulusChar F b r p = 1 := by
    rw [Units.blockModulusChar_apply, blockRadicalAdDet_eq_prod, Finset.prod_eq_one, map_one]
    · simp
    · intro x hx
      obtain ⟨hx, hlt⟩ := Finset.mem_filter.1 hx
      obtain ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩⟩ :=
        (Finset.mem_product.1 hx).imp Finset.mem_image.1 Finset.mem_image.1
      exact (hlt.ne (hi.symm.trans ((hb i j).trans hj))).elim
  -- So the value at `t * g` is `σ(t)` applied to the value at `g`.
  have key (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} A b r).obj W).obj) (t : leviSubgroup b F)
      (g : GL m F) : f.val.val (t * g) = W.obj.ρ t (f.val.val g) := by
    have h := normalizedParabolicIndGL_obj_apply_mul.{0, 0, 0, 0} r W f
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) g
    rw [hδ, leviProjection_inclusion, one_smul] at h
    exact h
  let ev : ((normalizedParabolicIndGL.{0, 0, 0, 0} A b r).obj W).obj →ₗ[A] W.obj :=
    { toFun f := f.val.val 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinj : Function.Injective ev := fun f f' hff' ↦ indFunctor_obj_ext.{0, 0, 0} fun g ↦ by
    have h := key f ⟨g, hL ▸ Subgroup.mem_top g⟩ 1
    have h' := key f' ⟨g, hL ▸ Subgroup.mem_top g⟩ 1
    rw [mul_one] at h h'
    exact h.trans ((congrArg _ hff').trans h'.symm)
  let Y := (twist _ (Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)).obj
      ((resFunctor A (continuousLeviProjection b F)).obj W)
  have hsurj : Function.Surjective ev := fun w ↦ by
    obtain ⟨f, hf⟩ := indEvalOne_surjective.{0, 0, 0} (H := blockTriangularGroup F b) Y w
    exact ⟨f, (indEvalOne_hom_apply.{0, 0, 0} Y f).symm.trans hf⟩
  refine ⟨hL, LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩, fun _ ↦ rfl, fun t f ↦ ?_⟩
  -- Right translation by `t` changes the value at `1` to the value at `t`.
  have h := key f t 1
  rw [mul_one] at h
  exact (congrArg f.val.val (one_mul (t : GL m F))).trans h

/-- **The trivial representation in a normalized induced representation.** The constant functions
embed the trivial representation of `GL m F` in the normalized induction of the character
`δ_P^{-1/2}` of the block diagonal matrices. For `GL₂` this is the trivial subrepresentation of the
normalized induction of `δ_B^{-1/2}` from the upper triangular subgroup `B`. -/
example (b : m → α) (r : Aˣ) :
    let χ : leviSubgroup b F →* Aˣ :=
      (blockModulusChar F b r)⁻¹.comp (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)
    ∃ hχ : IsSmoothCharacter χ, ∃ φ : of (trivial A (GL m F) A) ⟶
        (normalizedParabolicIndGL.{0, 0, 0, 0} A b r).obj ((twist χ hχ).obj (of (trivial A _ A))),
      ∀ (c : A) (g : GL m F), (φ.hom.hom c).val.val g = c := by
  intro χ
  have hχ : IsSmoothCharacter χ := (Units.isSmoothCharacter_blockModulusChar r).inv.comp
    (continuous_inclusion leviSubgroup_le_blockTriangularGroup)
  let P := blockTriangularGroup F b
  have hδ := Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r
  let Y := (twist _ hδ).obj
    ((resFunctor A (continuousLeviProjection b F)).obj ((twist χ hχ).obj (of (trivial A _ A))))
  have hY (p : P) (c : A) : Y.obj.ρ p c = c := by
    have h₁ := twist_obj_obj_ρ_apply _ hδ
      ((resFunctor A (continuousLeviProjection b F)).obj
        ((twist χ hχ).obj (of (trivial A _ A)))) p c
    have h₂ := twist_obj_obj_ρ_apply χ hχ (of (trivial A _ A)) (leviProjection b F p) c
    have h₃ : χ (leviProjection b F p) = (blockModulusChar F b r p)⁻¹ :=
      congrArg (·⁻¹) (Units.blockModulusChar_inclusion_leviProjection r p)
    rw [h₃, Units.blockModulusChar_def] at h₂
    exact h₁.trans ((congrArg (_ • ·) h₂).trans (smul_inv_smul _ _))
  let e : Rep.res P.subtype (of (trivial A (GL m F) A)).obj ⟶ Y.obj :=
    Rep.ofHom ⟨LinearMap.id, fun p ↦ LinearMap.ext fun c ↦ (hY p c).symm⟩
  exact ⟨hχ, resIndHomEquiv.{0, 0, 0} (of (trivial A (GL m F) A)) Y e, fun c g ↦
    resIndHomEquiv_apply_hom_hom_apply_val_val.{0, 0, 0} e c g⟩

end TauCeti.SmoothRep
