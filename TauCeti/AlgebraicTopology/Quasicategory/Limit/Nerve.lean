/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Slice.StrictSegal

/-!
# Limit cones in the nerve of a category

A cone `c` over a diagram `p : K ⟶ nerve C`, for any simplicial set `K`, is a limit cone in the
sense of quasicategories (`SSet.slice.IsLimit`) exactly when every cone `d` over `p` has exactly one
morphism from its cone point to that of `c` which is compatible with the legs
(`CategoryTheory.nerve.isLimit_iff`). The proof uses that the slices of the nerve are strict Segal
(`SSet.slice.isStrictSegal`), so that a terminal vertex is recognized on edges and triangles.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13.
-/

public section

universe v u
open CategoryTheory Opposite Simplicial

namespace CategoryTheory.nerve
open SSet SSet.slice
variable {C : Type u} [Category.{v} C] {K : SSet.{max u v}} {p : K ⟶ nerve C}

/-- Three edges of a nerve bound a triangle when their morphisms compose. -/
lemma nonempty_compStruct_of_homEquiv_comp {x y z : (nerve C) _⦋0⦌} {e₀₁ : (nerve C).Edge x y}
    {e₁₂ : (nerve C).Edge y z} {e₀₂ : (nerve C).Edge x z}
    (h : homEquiv e₀₁ ≫ homEquiv e₁₂ = homEquiv e₀₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := edgeMk_surjective e₀₁
  obtain ⟨g, rfl⟩ := edgeMk_surjective e₁₂
  obtain ⟨k, rfl⟩ := edgeMk_surjective e₀₂
  exact (nonempty_compStruct_iff f g k).2 (by
    simp only [homEquiv_edgeMk] at h
    exact h)

/-- A morphism of cone points compatible with the legs is an edge of the slice. -/
lemma exists_edge_homEquiv_map_π_eq {d c : (slice p) _⦋0⦌}
    (f : nerveEquiv ((π p).app _ d) ⟶ nerveEquiv ((π p).app _ c))
    (hf : ∀ k, f ≫ homEquiv (leg c k) = homEquiv (leg d k)) :
    ∃ η : (slice p).Edge d c, homEquiv (η.map (π p)) = f := by
  let e : (nerve C).Edge ((π p).app _ d) ((π p).app _ c) := homEquiv.symm f
  have h1 : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
    ext i; fin_cases i; rfl
  have hδ {Z : SSet.{max u v}} (z : Z _⦋1⦌) :
      Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op z = Z.δ 0 z := by
    rw [← h1]; rfl
  obtain ⟨t, ht, ht'⟩ := exists_lift_last (p := p) e.edge c ((hδ _).trans e.tgt_eq)
  rw [hδ] at ht'
  have hd : (slice p).δ 1 t = d := by
    refine ext_of_leg ?_ fun k ↦ ?_
    · rw [δ_naturality_apply, ht]; exact e.src_eq
    · obtain ⟨s⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := e) (e₁₂ := leg c k)
        (e₀₂ := leg d k) (by rw [Equiv.apply_symm_apply, hf])
      exact IsStrictSegal.compStruct_edge_eq (legCompStruct (Edge.mk t rfl ht') k) s
        (by exact ht) rfl
  refine ⟨Edge.mk t hd ht', ?_⟩
  rw [← Equiv.eq_symm_apply]
  exact Edge.ext ht

/-- **Limit cones in the nerve of a category.** A cone `c` over a diagram in the nerve of `C` is a
limit cone exactly when, for every cone `d`, exactly one morphism from the cone point of `d` to
that of `c` is compatible with the legs. -/
theorem isLimit_iff (c : (slice p) _⦋0⦌) : slice.IsLimit p c ↔ ∀ d : (slice p) _⦋0⦌,
    ∃! f : nerveEquiv ((π p).app _ d) ⟶ nerveEquiv ((π p).app _ c),
      ∀ k, f ≫ homEquiv (leg c k) = homEquiv (leg d k) := by
  have hcomp {d c : (slice p) _⦋0⦌} (η : (slice p).Edge d c) (k : K _⦋0⦌) :=
    homEquiv_comp (legCompStruct η k)
  rw [slice.isLimit_iff]
  constructor
  · intro hc d
    obtain ⟨η⟩ := hc.nonempty_edge d
    refine ⟨_, hcomp η, fun g hg ↦ ?_⟩
    obtain ⟨η', rfl⟩ := exists_edge_homEquiv_map_π_eq g hg
    obtain ⟨s⟩ := hc.nonempty_compStruct η' (.id c) η
    refine (Category.comp_id _).symm.trans (Eq.trans
      (congrArg (homEquiv (η'.map (π p)) ≫ ·) ?_) (homEquiv_comp (s.map (π p))))
    exact ((congrArg homEquiv (Edge.map_id c (π p))).trans (homEquiv_id _)).symm
  · intro h
    refine (isTerminalVertex_iff_of_isStrictSegal c).2 ⟨fun d ↦ ?_, fun x₀ x₁ e₀₁ e₁₂ e₀₂ ↦ ?_⟩
    · obtain ⟨f, hf, -⟩ := h d
      exact ⟨(exists_edge_homEquiv_map_π_eq f hf).choose⟩
    · obtain ⟨s⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := e₀₁.map (π p))
        (e₁₂ := e₁₂.map (π p)) (e₀₂ := e₀₂.map (π p))
        ((h x₀).unique (fun k ↦ by rw [Category.assoc, hcomp, hcomp]) (hcomp e₀₂))
      have h2 (i : Fin 2) : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ i.castSucc =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) := by
        fin_cases i <;> (ext j; fin_cases j; rfl)
      have hδ {Z : SSet.{max u v}} (z : Z _⦋2⦌) (i : Fin 2) :
          Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op z = Z.δ 0 (Z.δ i.castSucc z) := by
        rw [← h2 i, op_comp, Functor.map_comp_apply]; rfl
      obtain ⟨t, ht, ht'⟩ := exists_lift_last (p := p) s.simplex c (by
        rw [hδ _ 0]; exact (congrArg _ s.d₀).trans (e₁₂.map (π p)).tgt_eq)
      have h₀ : (slice p).δ 0 t = e₁₂.edge := eq_of_π_eq_of_δ_zero_eq
        (by rw [δ_naturality_apply, ht]; exact s.d₀)
        (((hδ t 0).symm.trans ht').trans e₁₂.tgt_eq.symm)
      have h₁ : (slice p).δ 1 t = e₀₂.edge := eq_of_π_eq_of_δ_zero_eq
        (by rw [δ_naturality_apply, ht]; exact s.d₁)
        (((hδ t 1).symm.trans ht').trans e₀₂.tgt_eq.symm)
      have h₂ : (slice p).δ 2 t = e₀₁.edge := eq_of_π_eq_of_δ_zero_eq
        (by rw [δ_naturality_apply, ht]; exact s.d₂)
        (((slice p).δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans
          ((congrArg _ h₀).trans (e₁₂.src_eq.trans e₀₁.tgt_eq.symm)))
      exact ⟨{ simplex := t, d₂ := h₂, d₀ := h₀, d₁ := h₁ }⟩

end CategoryTheory.nerve
