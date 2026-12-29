/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Pullback squares in the nerve of a category

A square in the nerve of a category `C` is a pullback square in the sense of quasicategories
(`SSet.IsPullbackSquare`) exactly when the square of its edges is a pullback square in `C`
(`CategoryTheory.nerve.isPullbackSquare_iff`). A cone over a cospan `p : Λ[2, 2] ⟶ nerve C` is a
limit cone exactly when its legs at the two sources of the cospan form a pullback square with the
two edges of `p` (`CategoryTheory.nerve.isLimit_horn₂₂_iff`). If the two edges of `p` have a
pullback in `C`, then `p` is the cospan of a pullback square
(`CategoryTheory.nerve.exists_isPullbackSquare_of_hasPullback`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13.
-/

public section

universe v u
open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory.nerve
open SSet SSet.slice
variable {C : Type u} [Category.{v} C]

/-- Whether edges of a nerve form a pullback square only depends on their `1`-simplices. -/
lemma isPullback_homEquiv_congr {x y z t x' y' z' t' : (nerve C) _⦋0⦌}
    {a : (nerve C).Edge x y} {b : (nerve C).Edge x z} {f : (nerve C).Edge y t}
    {g : (nerve C).Edge z t} {a' : (nerve C).Edge x' y'} {b' : (nerve C).Edge x' z'}
    {f' : (nerve C).Edge y' t'} {g' : (nerve C).Edge z' t'} (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) :
    IsPullback (homEquiv a) (homEquiv b) (homEquiv f) (homEquiv g) ↔
      IsPullback (homEquiv a') (homEquiv b') (homEquiv f') (homEquiv g') := by
  obtain rfl : x = x' := by rw [← a.src_eq, ← a'.src_eq, ha]
  obtain rfl : y = y' := by rw [← a.tgt_eq, ← a'.tgt_eq, ha]
  obtain rfl : z = z' := by rw [← b.tgt_eq, ← b'.tgt_eq, hb]
  obtain rfl : t = t' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  rw [Edge.ext ha, Edge.ext hb, Edge.ext hf, Edge.ext hg]

variable {p : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C}

/-- A commutative square on a cospan in a nerve is a cone. -/
lemma exists_cone_horn₂₂ {w : (nerve C) _⦋0⦌} (a : (nerve C).Edge w
      (p.app _ ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))))
    (b : (nerve C).Edge w
      (p.app _ ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))))
    (h : homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p) =
      homEquiv b ≫ homEquiv (horn₂₂.edge₁₂.map p)) :
    ∃ d : (slice p) _⦋0⦌,
      (leg d ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))).edge = a.edge ∧
        (leg d ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))).edge = b.edge := by
  obtain ⟨s⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := a) (e₁₂ := horn₂₂.edge₀₂.map p)
    (e₀₂ := homEquiv.symm (homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p)))
    (Equiv.apply_symm_apply _ _).symm
  obtain ⟨s'⟩ := nonempty_compStruct_of_homEquiv_comp (e₀₁ := b) (e₁₂ := horn₂₂.edge₁₂.map p)
    (e₀₂ := homEquiv.symm (homEquiv a ≫ homEquiv (horn₂₂.edge₀₂.map p)))
    (h.symm.trans (Equiv.apply_symm_apply _ _).symm)
  obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square s'
  have hp : square.cospan τ = p := by
    refine horn₂₂.isPushout.hom_ext (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_)
    · rw [square.ι_one_comp_cospan, ← square.edgeSnd_edge, h₂, SSet.yonedaEquiv_comp, Edge.map_edge,
        horn₂₂.edge₀₂_edge]
    · rw [square.ι_zero_comp_cospan, ← square.edgeFst_edge, h₄, SSet.yonedaEquiv_comp,
      Edge.map_edge,
        horn₂₂.edge₁₂_edge]
  let d : (slice p) _⦋0⦌ :=
    slice.objEquiv.symm ⟨square.coneIso.hom ≫ τ, by rw [← square.cospan_def, hp]⟩
  have hd : (slice.objEquiv d).val = square.coneIso.hom ≫ τ := by rw [Equiv.apply_symm_apply]
  exact ⟨d, (square.leg_edge_eq_edgeFst hd).trans h₁, (square.leg_edge_eq_edgeSnd hd).trans h₃⟩

/-- The legs of a cone over a cospan in a nerve form a commutative square. -/
lemma leg_horn₂₂_comm (d : (slice p) _⦋0⦌) :
    homEquiv (leg d _) ≫ homEquiv (horn₂₂.edge₀₂.map p) =
      homEquiv (leg d _) ≫ homEquiv (horn₂₂.edge₁₂.map p) :=
  (homEquiv_comp (legMapCompStruct d horn₂₂.edge₀₂)).trans
    (homEquiv_comp (legMapCompStruct d horn₂₂.edge₁₂)).symm

/-- Compatibility with the legs over a cospan is tested at its two sources. -/
lemma forall_comp_leg_horn₂₂_iff {c d : (slice p) _⦋0⦌}
    (f : nerveEquiv ((π p).app _ d) ⟶ nerveEquiv ((π p).app _ c)) :
    (∀ k, f ≫ homEquiv (leg c k) = homEquiv (leg d k)) ↔
      f ≫ homEquiv (leg c ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))) =
          homEquiv (leg d _) ∧
        f ≫ homEquiv (leg c ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))) =
          homEquiv (leg d _) := by
  refine ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h₀, h₁⟩ k ↦ ?_⟩
  obtain rfl | rfl | rfl := horn₂₂.vertex_cases k
  · exact h₀
  · exact h₁
  · rw [← homEquiv_comp (legMapCompStruct c horn₂₂.edge₀₂),
      ← homEquiv_comp (legMapCompStruct d horn₂₂.edge₀₂), ← Category.assoc, h₀]

/-- **Limit cones over a cospan in a nerve** are the pullback squares of the category. -/
theorem isLimit_horn₂₂_iff (c : (slice p) _⦋0⦌) : slice.IsLimit p c ↔
    IsPullback (homEquiv (leg c _)) (homEquiv (leg c _)) (homEquiv (horn₂₂.edge₀₂.map p))
      (homEquiv (horn₂₂.edge₁₂.map p)) := by
  rw [isLimit_iff]
  constructor
  · intro h
    have key (W : C)
        (a : W ⟶ nerveEquiv (p.app (op ⦋0⦌)
          ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂))))
        (b : W ⟶ nerveEquiv (p.app (op ⦋0⦌)
          ((Λ[2, 2] : SSet.{max u v}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂))))
        (hab : a ≫ homEquiv (horn₂₂.edge₀₂.map p) = b ≫ homEquiv (horn₂₂.edge₁₂.map p)) :
        ∃! l : W ⟶ nerveEquiv ((π p).app _ c),
          l ≫ homEquiv (leg c _) = a ∧ l ≫ homEquiv (leg c _) = b := by
      obtain ⟨w, rfl⟩ := nerveEquiv.surjective W
      obtain ⟨d, h₀, h₁⟩ := exists_cone_horn₂₂ (homEquiv.symm a) (homEquiv.symm b)
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab])
      obtain rfl : (π p).app _ d = w :=
        (leg d _).src_eq.symm.trans ((congrArg _ h₀).trans (homEquiv.symm a).src_eq)
      have e₀ := (Equiv.eq_symm_apply _).1 (Edge.ext h₀)
      have e₁ := (Equiv.eq_symm_apply _).1 (Edge.ext h₁)
      obtain ⟨l, hl, hu⟩ := h d
      exact ⟨l, ⟨(hl _).trans e₀, (hl _).trans e₁⟩, fun l' hl' ↦ hu l'
        ((forall_comp_leg_horn₂₂_iff l').2 ⟨hl'.1.trans e₀.symm, hl'.2.trans e₁.symm⟩)⟩
    exact ⟨⟨leg_horn₂₂_comm c⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose)
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose_spec.1.1)
      (fun s ↦ (key s.pt s.fst s.snd s.condition).choose_spec.1.2)
      fun s m h₁ h₂ ↦ (key s.pt s.fst s.snd s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩
  · intro h d
    refine ⟨h.lift _ _ (leg_horn₂₂_comm d), (forall_comp_leg_horn₂₂_iff _).2
      ⟨h.lift_fst _ _ _, h.lift_snd _ _ _⟩, fun l hl ↦ h.hom_ext ?_ ?_⟩
    · exact (hl _).trans (h.lift_fst _ _ _).symm
    · exact (hl _).trans (h.lift_snd _ _ _).symm

/-- **Pullback squares in a nerve.** A square in the nerve of a category is a pullback square
exactly when its edges form a pullback square in the category. -/
theorem isPullbackSquare_iff (σ : (Δ[1] ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    IsPullbackSquare σ ↔ IsPullback (homEquiv (square.edgeFst σ 0)) (homEquiv (square.edgeSnd σ 0))
      (homEquiv (square.edgeSnd σ 1)) (homEquiv (square.edgeFst σ 1)) := by
  have hc : (slice.objEquiv (square.cone σ)).val = square.coneIso.hom ≫ σ := square.objEquiv_cone σ
  rw [SSet.isPullbackSquare_iff, isLimit_horn₂₂_iff]
  exact isPullback_homEquiv_congr (square.leg_edge_eq_edgeFst hc) (square.leg_edge_eq_edgeSnd hc)
    (square.edge₀₂_map_cospan_edge σ) (square.edge₁₂_map_cospan_edge σ)

/-- A cospan in a nerve whose two edges have a pullback in the category is the cospan of a pullback
square. -/
theorem exists_isPullbackSquare_of_hasPullback
    [HasPullback (homEquiv (horn₂₂.edge₀₂.map p)) (homEquiv (horn₂₂.edge₁₂.map p))] :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ nerve C, square.cospan σ = p ∧ IsPullbackSquare σ := by
  have sq := IsPullback.of_hasPullback (homEquiv (horn₂₂.edge₀₂.map p))
    (homEquiv (horn₂₂.edge₁₂.map p))
  obtain ⟨w, hw⟩ := nerveEquiv.surjective (pullback (homEquiv (horn₂₂.edge₀₂.map p))
    (homEquiv (horn₂₂.edge₁₂.map p)))
  have sq' := sq.of_iso (eqToIso hw.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fst' := eqToHom hw ≫ pullback.fst _ _) (snd' := eqToHom hw ≫ pullback.snd _ _)
    (f' := homEquiv (horn₂₂.edge₀₂.map p)) (g' := homEquiv (horn₂₂.edge₁₂.map p))
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨d, h₀, h₁⟩ := exists_cone_horn₂₂ (p := p)
    (homEquiv.symm (eqToHom hw ≫ pullback.fst _ _))
    (homEquiv.symm (eqToHom hw ≫ pullback.snd _ _)) (by
      simp only [Equiv.apply_symm_apply]
      exact sq'.w)
  refine exists_isPullbackSquare_of_isLimit ((isLimit_horn₂₂_iff d).2
    ((isPullback_homEquiv_congr h₀ h₁ rfl rfl).2 ?_))
  simp only [Equiv.apply_symm_apply]
  exact sq'

end CategoryTheory.nerve
