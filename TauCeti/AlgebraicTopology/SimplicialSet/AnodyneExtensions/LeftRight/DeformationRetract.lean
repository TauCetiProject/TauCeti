/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn.Boundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Strong deformation retracts are left or right anodyne

Let `j : U ⟶ V` be a monomorphism of simplicial sets with a retraction `r : V ⟶ U`. If there is a
homotopy relative to `U` from `r ≫ j` to the identity of `V`, then `j` is left anodyne, and if
there is one from the identity to `r ≫ j`, then `j` is right anodyne. The direction of the homotopy
matters, since homotopies between maps of simplicial sets are not reversible.

Two examples are used for limits and Kan extensions in quasicategories. The inclusion of the last
vertex of `Δ[n]` is right anodyne. If `t : V ⟶ W` is a trivial fibration and the idempotent `r ≫ j`
lies over `W`, then `j` is left anodyne; in particular every section of a trivial fibration is left
anodyne.

The inclusion of the initial face of `Δ[n]` spanned by the vertices `0, …, j` is left anodyne, a
retraction being `k ↦ min k j`. Following the last vertex of that face, the inclusion of any vertex
of `Δ[n]` is anodyne. Pulled back along a Kan fibration over `Δ[n]`, this includes each fibre over a
vertex in the total space by an anodyne extension.

## Main results

* `SSet.leftAnodyneExtensions_of_homotopy`, `SSet.rightAnodyneExtensions_of_homotopy`: strong
  deformation retracts are left or right anodyne.
* `SSet.rightAnodyneExtensions_const_last`: the inclusion of the last vertex of `Δ[n]` is right
  anodyne.
* `SSet.leftAnodyneExtensions_stdSimplex_map_subinterval_zero`: the inclusion of an initial face of
  `Δ[n]` is left anodyne.
* `SSet.anodyneExtensions_stdSimplex_vertex`: the inclusion of any vertex of `Δ[n]` is anodyne.
* `SSet.RightFibration.exists_lift_last`: simplices lift along a right fibration with prescribed
  last vertex.
* `SSet.leftAnodyneExtensions_const_horn_vertex_zero`: the inclusion of the vertex `0` of the horn
  `Λ[n + 1, 0]` is left anodyne.
* `SSet.leftAnodyneExtensions_of_retraction_over`: a retract of the source of a trivial fibration,
  over its target, is left anodyne.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.1.2.11.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {U V W : SSet.{u}} {j : U ⟶ V} {r : V ⟶ U}

/-- A strong deformation retract `j : U ⟶ V`, with a homotopy relative to `U` from `r ≫ j` to the
identity, is left anodyne. -/
theorem leftAnodyneExtensions_of_homotopy (hr : j ≫ r = 𝟙 U) (H : Homotopy (r ≫ j) (𝟙 V))
    (hH : j ▷ Δ[1] ≫ H.h = fst _ _ ≫ j) : leftAnodyneExtensions j := by
  have : Mono j := mono_of_mono_fac hr
  rw [leftAnodyneExtensions_eq_llp]
  intro X Y p hp
  have : LeftFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₀_of_mono j p (H.h ≫ b) (r ≫ a) (fst _ _ ≫ a)
    (by simp [sq.w]) (by simp [sq.w, reassoc_of% hH]) (by simp [reassoc_of% hr])
  exact ⟨⟨{ l := ι₁ ≫ L
            fac_left := by rw [← ι₁_comp_assoc, hL]; simp
            fac_right := by simp [hLp] }⟩⟩

/-- A strong deformation retract `j : U ⟶ V`, with a homotopy relative to `U` from the identity to
`r ≫ j`, is right anodyne. -/
theorem rightAnodyneExtensions_of_homotopy (hr : j ≫ r = 𝟙 U) (H : Homotopy (𝟙 V) (r ≫ j))
    (hH : j ▷ Δ[1] ≫ H.h = fst _ _ ≫ j) : rightAnodyneExtensions j := by
  have : Mono j := mono_of_mono_fac hr
  rw [rightAnodyneExtensions_eq_llp]
  intro X Y p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₁_of_mono j p (H.h ≫ b) (r ≫ a) (fst _ _ ≫ a)
    (by simp [sq.w]) (by simp [sq.w, reassoc_of% hH]) (by simp [reassoc_of% hr])
  exact ⟨⟨{ l := ι₀ ≫ L
            fac_left := by rw [← ι₀_comp_assoc, hL]; simp
            fac_right := by simp [hLp] }⟩⟩

/-- The inclusion of the last vertex of `Δ[n]` is right anodyne. -/
theorem rightAnodyneExtensions_const_last (n : ℕ) :
    rightAnodyneExtensions
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) := by
  refine rightAnodyneExtensions_of_homotopy (r := stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (.mk' (stdSimplex.contractionLast n).h (by simp) (by simp)) ?_
  have h : (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) ▷ Δ[1] =
      lift (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (snd _ _) := by
    ext : 1 <;> simp
  rw [Homotopy.mk'_h, h, stdSimplex.lift_const_last_contractionLast_h, comp_const]

/-- The inclusion `SimplexCategory.subinterval 0 j h : Δ[j] ⟶ Δ[n]` of the initial face, spanned
by the vertices `0, …, j`, is left anodyne: sending each vertex `k` to `min k j` is a retraction
onto it, homotopic to the identity relative to the face since `min k j ≤ k`. -/
theorem leftAnodyneExtensions_stdSimplex_map_subinterval_zero {j n : ℕ} (h : 0 + j ≤ n) :
    leftAnodyneExtensions (stdSimplex.{u}.map (SimplexCategory.subinterval 0 j h)) := by
  -- `k ↦ min k j` is the subinterval retraction.
  set ε : ⦋j⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 j h
  let ρ : ⦋n⦌ ⟶ ⦋j⦌ := SimplexCategory.subintervalRetraction n 0 j
  have hερ : ε ≫ ρ = 𝟙 _ := SimplexCategory.subinterval_comp_subintervalRetraction 0 j h
  refine leftAnodyneExtensions_of_homotopy (r := stdSimplex.map ρ)
    (by rw [← Functor.map_comp, hερ, CategoryTheory.Functor.map_id])
    (.mk' (stdSimplex.homotopyOfLE (ρ ≫ ε) (𝟙 _)
        fun k ↦ Fin.le_iff_val_le_val.2 (by simp [ε, ρ])).h
      (by rw [(stdSimplex.homotopyOfLE _ _ _).h₀, CategoryTheory.Functor.map_comp])
      (by rw [(stdSimplex.homotopyOfLE _ _ _).h₁, CategoryTheory.Functor.map_id])) ?_
  -- On the face the homotopy is constant, since `ρ ≫ ε` fixes the vertices of the face.
  refine stdSimplex.hom_ext fun ⟨x, t⟩ ↦ stdSimplex.ext _ _ fun i ↦ ?_
  have hx : (ε ≫ ρ ≫ ε).toOrderHom (x i) = ε.toOrderHom (x i) := by
    rw [reassoc_of% hερ]
  -- The first projection of `Δ[j] ⊗ Δ[1]` is `Prod.fst` on simplices, by definition of the
  -- cartesian product of types; Mathlib states no evaluation lemma for it.
  have hfst : (fst Δ[j] Δ[1]).app (Opposite.op ⦋0⦌) (x, t) = x := rfl
  rw [Homotopy.mk'_h, NatTrans.comp_app_apply, NatTrans.comp_app_apply, Monoidal.whiskerRight_app,
    SSet.whiskerRight_app_apply, hfst, stdSimplex.homotopyOfLE_h_app_apply,
    stdSimplex.hom_app_apply, stdSimplex.yonedaEquiv_map_apply]
  split_ifs
  · simpa only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] using hx
  · rw [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]

/-- The inclusion of any vertex of `Δ[n]` is anodyne. It is the inclusion of the last vertex of the
initial face ending at that vertex, which is right anodyne, followed by the inclusion of that face,
which is left anodyne. -/
theorem anodyneExtensions_stdSimplex_vertex {n : ℕ} (v : Δ[0] ⟶ (Δ[n] : SSet.{u})) :
    anodyneExtensions v := by
  set j := stdSimplex.obj₀Equiv (yonedaEquiv v)
  have h : 0 + j.val ≤ n := by omega
  -- The inclusion of the face sends its last vertex `j` to the vertex `j` of `Δ[n]`.
  have hv : v = const (stdSimplex.obj₀Equiv.symm (Fin.last j.val)) ≫
      stdSimplex.map (SimplexCategory.subinterval 0 j.val h) := by
    rw [← stdSimplex.map_const_zero, ← Functor.map_comp, SimplexCategory.const_subinterval_eq,
      stdSimplex.map_const_zero, eq_const_yonedaEquiv v,
      ← stdSimplex.obj₀Equiv.symm_apply_apply (yonedaEquiv v)]
    exact congrArg (const ∘ stdSimplex.obj₀Equiv.symm) (Fin.ext (by simp [j]))
  rw [hv]
  exact anodyneExtensions.comp_mem _ _
    (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_const_last _))
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyneExtensions_stdSimplex_map_subinterval_zero h))

/-- Simplices lift along a right fibration with prescribed last vertex. -/
lemma RightFibration.exists_lift_last {X Y : SSet.{u}} (f : X ⟶ Y) [RightFibration f] {n : ℕ}
    (s : Y _⦋n⦌) (c : X _⦋0⦌)
    (h : Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s = f.app _ c) :
    ∃ t : X _⦋n⦌, f.app _ t = s ∧
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op t = c := by
  have hv {Z : SSet.{u}} (l : Δ[n] ⟶ Z) :
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (yonedaEquiv l) =
        l.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
    -- The `rfl` says that the identity simplex of `Δ[n]` has last vertex `Fin.last n`.
    (NatTrans.naturality_apply l _ _).symm.trans rfl
  have sq : CommSq (const c : Δ[0] ⟶ X)
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) f
      (yonedaEquiv.symm s) := ⟨by
    rw [const_comp, const_comp, ← hv, Equiv.apply_symm_apply, h]⟩
  have hl : HasLiftingProperty
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) f :=
    (rightAnodyneExtensions_const_last n).hasLiftingProperty _
  obtain ⟨l, h₁, h₂⟩ := (hl.sq_hasLift sq).exists_lift.some
  refine ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, h₂, Equiv.apply_symm_apply], ?_⟩
  rw [hv]
  have := congrArg yonedaEquiv h₁
  rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at this

/-- The inclusion of the vertex `0` of the horn `Λ[n + 1, 0]` is left anodyne: the contraction of
`Δ[n + 1]` onto its vertex `0` preserves the horn. -/
theorem leftAnodyneExtensions_const_horn_vertex_zero (n : ℕ) :
    leftAnodyneExtensions (const (horn.vertex.{u} n 0) : Δ[0] ⟶ (Λ[n + 1, 0] : SSet.{u})) := by
  have hr : Subcomplex.range (Λ[n + 1, 0].ι ▷ Δ[1] ≫ (stdSimplex.contraction.{u} (n + 1)).h) ≤
      Λ[n + 1, 0] := by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    have hx := x.property
    rw [mem_horn_iff_notMem_range] at hx ⊢
    obtain ⟨j, hj, hjx⟩ := hx
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    rw [NatTrans.comp_app_apply, Monoidal.whiskerRight_app, SSet.whiskerRight_app_apply,
      Subfunctor.ι_app, stdSimplex.contraction_h_app_apply] at hk
    split_ifs at hk with h
    · exact hj hk.symm
    · exact hjx ⟨k, hk⟩
  refine leftAnodyneExtensions_of_homotopy (r := stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (.mk' (Subcomplex.lift _ hr) ?_ ?_) ?_
  · rw [← cancel_mono Λ[n + 1, 0].ι]
    simp
  · rw [← cancel_mono Λ[n + 1, 0].ι]
    simp
  · have h : (const (horn.vertex.{u} n 0) : Δ[0] ⟶ _) ▷ Δ[1] ≫ Λ[n + 1, 0].ι ▷ Δ[1] =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) := by
      ext : 1 <;> simp [← comp_whiskerRight]
    rw [← cancel_mono Λ[n + 1, 0].ι, Homotopy.mk'_h, Category.assoc, Subcomplex.lift_ι,
      reassoc_of% h, stdSimplex.lift_const_zero_contraction_h]
    simp

/-- Let `t : V ⟶ W` be a trivial fibration and `j : U ⟶ V` a map with a retraction `r`. If the
idempotent `r ≫ j` of `V` lies over `W`, then `j` is left anodyne. In particular (`r = t`), every
section of a trivial fibration is left anodyne. -/
theorem leftAnodyneExtensions_of_retraction_over {t : V ⟶ W} (ht : (monomorphisms SSet.{u}).rlp t)
    (hr : j ≫ r = 𝟙 U) (hrt : r ≫ j ≫ t = t) : leftAnodyneExtensions j := by
  have : Mono j := mono_of_mono_fac hr
  -- Glue `r ≫ j` and the identity on the ends of the cylinder with the constant homotopy on `U`.
  let Z : Option Bool → SSet.{u} := fun o ↦ o.elim (U ⊗ Δ[1]) fun _ ↦ V
  let f : ∀ o, Z o ⟶ V ⊗ Δ[1]
    | none => j ▷ Δ[1]
    | some false => ι₀
    | some true => ι₁
  let g : ∀ o, Z o ⟶ V
    | none => fst _ _ ≫ j
    | some false => r ≫ j
    | some true => 𝟙 V
  have hrj {n} (u : U.obj n) : r.app n (j.app n u) = u := congr($(hr).app n u)
  have hends {n} (v w : V.obj n) : ι₀.app n v ≠ ι₁.app n w := fun h ↦ by
    have : ι₀.app n v ∈ (⊥ : (V ⊗ Δ[1]).Subcomplex).obj n := by
      rw [← range_ι₀_inf_range_ι₁]
      exact ⟨⟨v, rfl⟩, ⟨w, h.symm⟩⟩
    simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false] at this
  obtain ⟨φ, hφ⟩ := Subfunctor.exists_desc_iSup_range f g fun o o' n z w hzw ↦ by
    -- Away from the start of the cylinder, `g` is the projection to `V`.
    have h₁ := congr((fst V Δ[1]).app n $hzw)
    match o, o' with
    | none, none | none, some true | some true, none | some true, some true => exact h₁
    | some false, some false => exact congr(j.app n (r.app n $h₁))
    | some false, none => exact congr(j.app n (r.app n $h₁)).trans congr(j.app n $(hrj _))
    | none, some false => exact congr(j.app n $(hrj _)).symm.trans congr(j.app n (r.app n $h₁))
    | some false, some true => exact (hends _ _ hzw).elim
    | some true, some false => exact (hends _ _ hzw.symm).elim
  let S := ⨆ o, Subcomplex.range (f o)
  have hφt : φ ≫ t = S.ι ≫ fst _ _ ≫ t := Subfunctor.hom_ext_iSup_range fun o ↦ by
    rw [← Category.assoc, hφ, Subfunctor.lift_ι_assoc]
    rcases o with _ | _ | _
    · exact (by simp : (fst U Δ[1] ≫ j) ≫ t = j ▷ Δ[1] ≫ fst V Δ[1] ≫ t)
    · exact (by simpa using hrt : (r ≫ j) ≫ t = ι₀ ≫ fst V Δ[1] ≫ t)
    · exact (by simp : 𝟙 V ≫ t = ι₁ ≫ fst V Δ[1] ≫ t)
  have sq : CommSq φ S.ι t (fst _ _ ≫ t) := ⟨hφt⟩
  have := ht _ (monomorphisms.infer_property S.ι)
  have hf (o : Option Bool) : f o ≫ sq.lift = g o := by
    have h := congr(Subfunctor.lift (f o) (le_iSup (fun o ↦ Subcomplex.range (f o)) o) ≫
      $sq.fac_left)
    rwa [hφ o, Subfunctor.lift_ι_assoc] at h
  exact leftAnodyneExtensions_of_homotopy hr (.mk' sq.lift (hf (some false)) (hf (some true)))
    (hf none)

end SSet
