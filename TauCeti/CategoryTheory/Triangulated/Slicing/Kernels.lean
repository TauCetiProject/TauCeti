/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# The slices of a slicing have kernels

For a slicing `s` of a pretriangulated category `C`, the slice `P φ` need not be abelian, but every
morphism of `P φ` has a kernel in `P φ`. The octahedral axiom is not assumed. For the slicing of a
pre-stability condition on a triangulated category the slices are abelian
(`TauCeti.PreStabilityCondition.instAbelianFullSubcategoryP`).

An object `E` of `P((-∞, φ])` has a largest part in `P φ`: a map `K ⟶ E` with `K` in `P φ`, through
which every map to `E` from an object of `P φ` factors uniquely
(`TauCeti.Slicing.exists_hom_comp_bijective_of_interval_Iic`). The kernel of a morphism `X ⟶ Y` of
`P φ` is the largest part in `P φ` of the first vertex `W` of a distinguished triangle
`W ⟶ X ⟶ Y ⟶ W⟦1⟧`.

## Main results

* `TauCeti.Slicing.exists_hom_comp_bijective_of_interval_Iic`: the largest part in `P φ` of an
  object of `P((-∞, φ])`.
* An instance that the full subcategory `P φ` has kernels.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (s : Slicing C) {φ : ℝ} {E : C}

/-- An object `E` of `P((-∞, φ])` has a largest part in `P φ`: a map `K ⟶ E` from an object of `P φ`
through which every map to `E` from an object of `P φ` factors uniquely. -/
theorem exists_hom_comp_bijective_of_interval_Iic (hE : s.interval (Iic φ) E) :
    ∃ (K : C) (k : K ⟶ E), s.P φ K ∧
      ∀ W, s.P φ W → Function.Bijective fun u : W ⟶ K ↦ u ≫ k := by
  obtain ⟨F, h⟩ := s.interval_iff.1 hE
  have key (i : Fin (F.n + 1)) : ∃ (K : C) (k : K ⟶ F.obj i), s.P φ K ∧
      ∀ W, s.P φ W → Function.Bijective fun u : W ⟶ K ↦ u ≫ k := by
    induction i using Fin.induction with
    | zero =>
      exact ⟨_, 𝟙 _, (s.P φ).prop_of_isZero F.isZero_obj_zero,
        fun W _ ↦ (Iso.refl (F.obj 0)).homToEquiv.bijective⟩
    | succ i ih =>
      obtain hi | hi := (mem_Iic.1 (h i)).lt_or_eq
      · -- The factor `Aᵢ` has phase below `φ`, so `Eᵢ` and `Eᵢ₊₁` have the same part in `P φ`.
        obtain ⟨K, k, hK, hk⟩ := ih
        refine ⟨K, k ≫ F.mor i, hK, fun W hW ↦ ?_⟩
        have hb : Function.Bijective fun f : W ⟶ F.obj i.castSucc ↦ f ≫ F.mor i :=
          ⟨s.comp_mor_injective F i (by linarith) hW,
            F.exists_comp_mor_eq i fun _ g hB ↦ s.hom_eq_zero hi hW hB g⟩
        simpa [Function.comp_def] using hb.comp (hk W hW)
      · -- The factor `Aᵢ` has phase `φ`, so all factors of `Eᵢ₊₁` do, and `Eᵢ₊₁` lies in `P φ`.
        refine ⟨_, 𝟙 _, F.prop_obj_of_forall_factor (s.P φ) i.succ fun j hj ↦ ?_,
          fun W _ ↦ (Iso.refl (F.obj i.succ)).homToEquiv.bijective⟩
        have hj' : F.phase j = φ := (mem_Iic.1 (h j)).antisymm
          (hi.ge.trans (F.phase_strictAnti.antitone (Fin.castSucc_lt_succ_iff.1 hj)))
        rw [← hj']
        exact F.mem_factor j
  obtain ⟨K, k, hK, hk⟩ := key (Fin.last F.n)
  exact ⟨K, k ≫ F.isoTop.hom, hK, fun W hW ↦ by
    simpa [Function.comp_def] using ((F.isoTop.homToEquiv (Z := W)).comp_bijective _).2 (hk W hW)⟩

/-- **The slices of a slicing have kernels.** The kernel in `P φ` of a morphism `X ⟶ Y` is the
largest part in `P φ` of the first vertex `W` of a distinguished triangle `W ⟶ X ⟶ Y ⟶ W⟦1⟧`. -/
instance (φ : ℝ) : HasKernels (s.P φ).FullSubcategory where
  has_limit {X Y} f := by
    obtain ⟨W, p, q, hT⟩ := distinguished_cocone_triangle₁ f.hom
    -- `Y⟦-1⟧` lies in `P (φ - 1)`, so it receives no nonzero map from `P ψ` when `φ ≤ ψ`.
    have hp {ψ : ℝ} (hψ : φ ≤ ψ) {A : C} (hA : s.P ψ A) :
        Function.Injective fun u : A ⟶ W ↦ u ≫ p :=
      Triangle.comp_mor₁_injective _ hT <| s.hom_eq_zero (φ₂ := φ + (-1 : ℤ))
        (by push_cast; linarith) hA ((s.shift_int_iff φ (-1) Y.obj).2 Y.property)
    -- `X` receives no nonzero map from a phase above `φ`, so neither does `W`.
    have hW : s.interval (Iic φ) W := s.interval_iff.2 ⟨s.hnFiltration W, fun i ↦ by
      have := NeZero.of_pos i.pos
      refine ((s.hnFiltration W).phase_le_phase_zero i).trans (not_lt.1 fun hlt ↦ ?_)
      obtain ⟨u, hu⟩ := s.exists_hom_from_factor_zero_ne_zero (s.hnFiltration W)
      have hA := (s.hnFiltration W).mem_factor 0
      exact hu (hp hlt.le hA ((s.hom_eq_zero hlt hA X.property _).trans zero_comp.symm))⟩
    obtain ⟨K, k, hK, hk⟩ := s.exists_hom_comp_bijective_of_interval_Iic hW
    let ι : (⟨K, hK⟩ : (s.P φ).FullSubcategory) ⟶ X := homMk (k ≫ p)
    have hι : ι ≫ f = 0 := by
      ext
      simpa [ι] using congr(k ≫ $(comp_distTriang_mor_zero₁₂ _ hT))
    have : Mono ι := ⟨fun {A} a b h ↦ hom_ext _ <| (hk A.obj A.property).1 <|
      hp le_rfl A.property <| by simpa [ι] using congr(($h).hom)⟩
    refine ⟨⟨KernelFork.ofι ι hι, KernelFork.IsLimit.ofι' _ _ fun {A} g hg ↦ Classical.choice ?_⟩⟩
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT g.hom congr(($hg).hom)
    obtain ⟨w, rfl⟩ := (hk A.obj A.property).2 u
    exact ⟨⟨homMk w, by ext; simpa [ι] using hu.symm⟩⟩

end TauCeti.Slicing
