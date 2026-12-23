/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Restricting cones along the boundary of a prism

Let `S` be a subcomplex of a simplicial set `P`, let `Φ` be a diagram on the prism `P ⊗ Δ[n]` in a
quasicategory, and suppose that over the last vertex of `Δ[n]` the restriction of cones from `P` to
`S` is a trivial fibration. Then the restriction of cones over `Φ` to `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])` is
a trivial fibration too. The proof is an induction on `n`: the union over `∂Δ[n + 1]` is obtained
from the union over the horn `Λ[n + 1, 0]`, whose inclusion into the prism is left anodyne, by
gluing the prism over the face opposite to the vertex `0`.

As a consequence, for a diagram on `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` and a vertex `p` of `P` whose
inclusion is left anodyne, cones restrict to the vertex `(p, 0)` by a trivial fibration.

## Main definitions

* `SSet.prismLast`: the end `P ⟶ P ⊗ Δ[n]` of a prism over the last vertex of `Δ[n]`.

## Main results

* `SSet.slice.rlp_map_comp`, `SSet.slice.rlp_map_of_comp_left`,
  `SSet.slice.rlp_map_of_comp_right`: two out of three for the maps of diagrams along which the
  restriction of cones is a trivial fibration.
* `SSet.slice.rlp_map_unionProd_boundary_ι`: the restriction of cones over a prism.
* `SSet.slice.rlp_map_const_unionProd_boundary`: the restriction of cones to a vertex over the
  vertex `0` of `Δ[n + 1]`.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet.Subcomplex

namespace SSet

variable {K L M C : SSet.{u}}

namespace slice

/-- If the restrictions of cones along `j` and then along `i` are trivial fibrations, so is the
restriction of cones along `i ≫ j`. -/
lemma rlp_map_comp {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r) (h : (i ≫ j) ≫ p ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi)) :
    (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C) h) := by
  have := (monomorphisms SSet.{u}).rlp.comp_mem _ _ h₁ h₂
  rw [map_comp] at this
  convert this using 2
  simp

/-- If the restrictions of cones along `j` and along `i ≫ j` are trivial fibrations, so is the
restriction of cones along `i`. -/
lemma rlp_map_of_comp_left {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r) (h : (i ≫ j) ≫ p ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C) h)) :
    (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi) := by
  have := isSplitEpi_of_rlp_monomorphisms h₁
  refine (monomorphisms SSet.{u}).rlp_of_precomp_of_isSplitEpi (p := map j (𝟙 C) hj) ?_
  rw [map_comp]
  convert h₂ using 2
  simp

/-- For a quasicategory `C` and a monomorphism `j`, if the restrictions of cones along `i` and along
`i ≫ j` are trivial fibrations, so is the restriction of cones along `j`. -/
lemma rlp_map_of_comp_right [Quasicategory C] {i : M ⟶ L} {j : L ⟶ K} [Mono j] {p : K ⟶ C}
    {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r) (h : (i ≫ j) ≫ p ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C) h)) :
    (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj) := by
  obtain rfl : j ≫ p = q := by simpa using hj
  refine RightFibration.rlp_monomorphisms_of_comp (map j (𝟙 C) hj) (map i (𝟙 C) hi) ?_ h₁
  rw [map_comp]
  convert h₂ using 2
  simp

end slice

section prism

variable {P : SSet.{u}} (S : P.Subcomplex)

/-- The end `P ⊗ {n}` of the prism `P ⊗ Δ[n]` over its last vertex. -/
noncomputable def prismLast (P : SSet.{u}) (n : ℕ) : P ⟶ P ⊗ Δ[n] :=
  lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm (Fin.last n)))

/-- The defining formula for the last end of a prism. -/
lemma prismLast_def (P : SSet.{u}) (n : ℕ) :
    prismLast P n = lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) :=
  (rfl)

/-- The last end of the prism is natural in the base. -/
@[reassoc]
lemma prismLast_whiskerRight {P Q : SSet.{u}} (f : P ⟶ Q) (n : ℕ) :
    prismLast P n ≫ f ▷ Δ[n] = f ≫ prismLast Q n := by
  rw [prismLast, prismLast, lift_whiskerRight, comp_lift, comp_const, Category.comp_id,
    Category.id_comp]

/-- The preimage of the horn `Λ[n + 1, 0]` in its missing face is the boundary of that face. -/
private lemma preimage_horn_δ_zero (n : ℕ) :
    Λ[n + 1, 0].preimage (stdSimplex.{u}.δ (0 : Fin (n + 2))) = ∂Δ[n] := by
  ext ⟨⟨d⟩⟩ x
  have hx : ⇑((stdSimplex.{u}.δ (0 : Fin (n + 2))).app (Opposite.op ⦋d⦌) x) = Fin.succ ∘ x := rfl
  change (stdSimplex.{u}.δ (0 : Fin (n + 2))).app (Opposite.op ⦋d⦌) x ∈ Λ[n + 1, 0].obj _ ↔ _
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range, hx]
  simp [Fin.exists_fin_succ]

/-- The boundary of `Δ[n + 1]` is the union of its face opposite to the vertex `0` and of the horn
`Λ[n + 1, 0]`. -/
private lemma range_δ_zero_sup_horn (n : ℕ) :
    Subcomplex.range (stdSimplex.{u}.δ (0 : Fin (n + 2))) ⊔ Λ[n + 1, 0] = ∂Δ[n + 1] := by
  rw [boundary_eq_iSup, horn_eq_iSup, stdSimplex.range_δ]
  refine le_antisymm (sup_le (le_iSup (fun i ↦ stdSimplex.face.{u} {i}ᶜ) 0)
    (iSup_le fun j ↦ le_iSup (fun i ↦ stdSimplex.face.{u} {i}ᶜ) j.val)) (iSup_le fun j ↦ ?_)
  by_cases hj : j = 0
  · exact hj ▸ le_sup_left
  · exact le_sup_of_le_right (le_iSup (fun i : ({0}ᶜ : Set (Fin (n + 2))) ↦
      stdSimplex.face.{u} {i.val}ᶜ) ⟨j, hj⟩)

/-- Let `u : X ⟶ Y` be a monomorphism, `V` a subcomplex of `Y`, `Q` its preimage under `u`, and
`U` the union of `V` and the range of `u`. Then `U` is the pushout of `X` and `V` along `Q`. -/
private lemma isPushout_of_preimage_eq {X Y : SSet.{u}} (u : X ⟶ Y) [Mono u] {U V : Y.Subcomplex}
    {Q : X.Subcomplex} (hQ : V.preimage u = Q) (hU : Subcomplex.range u ⊔ V = U)
    (h₁ : Subcomplex.range (Q.ι ≫ u) ≤ V) (h₂ : Subcomplex.range u ≤ U) (h₃ : V ≤ U) :
    IsPushout Q.ι (Subcomplex.lift (Q.ι ≫ u) h₁) (Subcomplex.lift u h₂) (homOfLE h₃) := by
  subst hQ hU
  exact Subfunctor.isPushout_preimage V u fun d ↦
    ((mono_iff_injective (u.app d)).1 inferInstance).injOn

private lemma unionProd_horn_le (n : ℕ) : unionProd S Λ[n + 1, 0] ≤ unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_zero_sup_horn]
  exact sup_le_sup_right (Subcomplex.prod_monotone le_rfl le_sup_right) _

private lemma preimage_unionProd_horn (n : ℕ) :
    (unionProd S Λ[n + 1, 0]).preimage (P ◁ stdSimplex.δ 0) = unionProd S ∂Δ[n] := by
  rw [← preimage_horn_δ_zero]
  rfl

private lemma range_whiskerLeft_δ_zero_sup (n : ℕ) :
    Subcomplex.range (P ◁ stdSimplex.δ (0 : Fin (n + 2))) ⊔ unionProd S Λ[n + 1, 0] =
      unionProd S ∂Δ[n + 1] := by
  rw [← range_δ_zero_sup_horn, ← id_tensorHom, Subcomplex.range_tensorHom]
  ext d x
  simp [unionProd, Set.mem_prod (α := P.obj d), or_assoc]

/-- The face of the prism `P ⊗ Δ[n + 1]` over the face of `Δ[n + 1]` opposite to the vertex `0`, as
a part of `(P ⊗ ∂Δ[n + 1]) ∪ (S ⊗ Δ[n + 1])`. -/
private noncomputable def prismFace (n : ℕ) : P ⊗ Δ[n] ⟶ (unionProd S ∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.lift (P ◁ stdSimplex.δ 0) (le_sup_left.trans (range_whiskerLeft_δ_zero_sup S n).le)

/-- `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` is obtained from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, 0])` by
gluing the face `P ⊗ Δ[n]` along `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`. -/
private lemma isPushout_prismFace (n : ℕ) :
    IsPushout (unionProd S ∂Δ[n]).ι
      (Subcomplex.lift ((unionProd S ∂Δ[n]).ι ≫ P ◁ stdSimplex.δ 0)
        (B := unionProd S Λ[n + 1, 0]) (by
        rw [Subcomplex.range_comp, Subcomplex.image_le_iff, preimage_unionProd_horn]
        exact (Subfunctor.range_ι _).le))
      (prismFace S n) (homOfLE (unionProd_horn_le S n)) :=
  have : Mono (P ◁ stdSimplex.{u}.δ (0 : Fin (n + 2))) := ⟨fun f g h ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simpa using h =≫ fst _ _)
      ((cancel_mono (stdSimplex.δ 0)).1 (by simpa using h =≫ snd _ _))⟩
  isPushout_of_preimage_eq _ (preimage_unionProd_horn S n) (range_whiskerLeft_δ_zero_sup S n) _ _ _

variable {S}

/-- Restricting cones from `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` to
`(S ⊗ Δ[n + 1]) ∪ (P ⊗ Λ[n + 1, 0])` is a base change of restricting them from the missing face to
its boundary part. -/
private lemma rlp_map_homOfLE_horn (n : ℕ) (Φ : (unionProd S ∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (h : (monomorphisms SSet.{u}).rlp (slice.map (unionProd S ∂Δ[n]).ι (𝟙 C) (by simp) :
      slice (prismFace S n ≫ Φ) ⟶ slice ((unionProd S ∂Δ[n]).ι ≫ prismFace S n ≫ Φ))) :
    (monomorphisms SSet.{u}).rlp (slice.map (homOfLE (unionProd_horn_le S n)) (𝟙 C) (by simp) :
      slice Φ ⟶ slice (homOfLE (unionProd_horn_le S n) ≫ Φ)) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (slice.isPullback_map_of_isPushout (isPushout_prismFace S n) (by simp) (by simp) (by simp)
      (by simp [← (isPushout_prismFace S n).w_assoc])) h

private lemma leftAnodyneExtensions_unionProd_horn_ι (n : ℕ) :
    leftAnodyneExtensions (unionProd S Λ[n + 1, 0]).ι :=
  leftAnodyneExtensions_unionProd_ι _ _ (.horn_ι (Fin.last_pos))

@[reassoc (attr := simp)]
private lemma prismLast_whiskerLeft_δ_zero (n : ℕ) :
    prismLast P n ≫ P ◁ stdSimplex.δ 0 = prismLast P (n + 1) := by
  rw [prismLast, prismLast, lift_whiskerLeft, const_comp]
  congr 2

@[reassoc (attr := simp)]
private lemma prismFace_ι (n : ℕ) :
    prismFace S n ≫ (unionProd S ∂Δ[n + 1]).ι = P ◁ stdSimplex.δ 0 := by
  simp [prismFace]

private lemma fstStdSimplexZeroIso_inv_eq_prismLast :
    (fstStdSimplexZeroIso P).inv = prismLast P 0 := by
  rw [fstStdSimplexZeroIso_inv, prismLast]
  congr 1

private lemma preimage_fstStdSimplexZeroIso_hom :
    S.preimage (fstStdSimplexZeroIso P).hom = unionProd S ∂Δ[0] := by
  ext d x
  rw [mem_unionProd_iff, boundary_zero, fstStdSimplexZeroIso_hom]
  exact ⟨Or.inr, fun h ↦ h.resolve_left (by simp)⟩

variable [Quasicategory C]

/-- **Cones over a prism.** Let `S` be a subcomplex of `P` and `Φ : P ⊗ Δ[n] ⟶ C` a diagram in a
quasicategory. If, over the last vertex of `Δ[n]`, restricting cones from `P` to `S` is a trivial
fibration, then so is the restriction of cones over `Φ` to `(S ⊗ Δ[n]) ∪ (P ⊗ ∂Δ[n])`. -/
theorem slice.rlp_map_unionProd_boundary_ι (n : ℕ) (Φ : P ⊗ Δ[n] ⟶ C)
    (h : (monomorphisms SSet.{u}).rlp (slice.map S.ι (𝟙 C) (by simp) :
      slice (prismLast P n ≫ Φ) ⟶ slice (S.ι ≫ prismLast P n ≫ Φ))) :
    (monomorphisms SSet.{u}).rlp (slice.map (unionProd S ∂Δ[n]).ι (𝟙 C) (by simp) :
      slice Φ ⟶ slice ((unionProd S ∂Δ[n]).ι ≫ Φ)) := by
  induction n with
  | zero =>
    let e := Subcomplex.isoOfPreimageEq (fstStdSimplexZeroIso P).symm
      (preimage_fstStdSimplexZeroIso_hom (S := S))
    have he : e.hom ≫ (unionProd S ∂Δ[0]).ι = S.ι ≫ prismLast P 0 := by
      rw [Subcomplex.isoOfPreimageEq_hom_ι, ← fstStdSimplexZeroIso_inv_eq_prismLast]
      rfl
    have : IsIso (prismLast P 0) := fstStdSimplexZeroIso_inv_eq_prismLast (P := P) ▸ inferInstance
    refine slice.rlp_map_of_comp_right (i := e.hom) (r := S.ι ≫ prismLast P 0 ≫ Φ) _
      (by simp [reassoc_of% he]) (by simp [reassoc_of% he])
      (rlp_of_isIso _ _) ?_
    have := slice.rlp_map_comp (i := S.ι) (j := prismLast P 0) (p := Φ) (by simp) (by simp)
      (by simp) (of_isIso _ _) h
    convert this using 2
  | succ n ih =>
    have h' := rlp_map_homOfLE_horn n ((unionProd S ∂Δ[n + 1]).ι ≫ Φ) (by
      refine (slice.rlp_map_iff_of_eq _ _ (prismFace_ι_assoc n Φ).symm _ _).1
        (ih (P ◁ stdSimplex.δ 0 ≫ Φ) ?_)
      exact (slice.rlp_map_iff_of_eq _ _ (prismLast_whiskerLeft_δ_zero_assoc n Φ).symm _ _).1 h)
    exact slice.rlp_map_of_comp_right (i := homOfLE (unionProd_horn_le S n)) _ _ (by simp) h'
      ((slice.map_mem_iff _ _ _).2
        (slice.rlp_map_of_leftAnodyneExtensions _ (leftAnodyneExtensions_unionProd_horn_ι n)))

/-- The vertex `0` of the horn `Λ[n + 1, 0]`. -/
private def hornVertexZero (n : ℕ) : (Λ[n + 1, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last _, Fin.last_pos.ne', ?_⟩
    rintro ⟨k, hk⟩
    exact absurd hk Fin.last_pos.ne⟩

@[simp]
private lemma hornVertexZero_coe (n : ℕ) :
    (hornVertexZero.{u} n).val = stdSimplex.obj₀Equiv.symm 0 :=
  (rfl)

/-- The inclusion of the vertex `0` of the horn `Λ[n + 1, 0]` is left anodyne: the contraction of
`Δ[n + 1]` onto its vertex `0` preserves the horn. -/
private lemma leftAnodyneExtensions_const_hornVertexZero (n : ℕ) :
    leftAnodyneExtensions (const (hornVertexZero.{u} n) : Δ[0] ⟶ (Λ[n + 1, 0] : SSet.{u})) := by
  have hr : Subcomplex.range (Λ[n + 1, 0].ι ▷ Δ[1] ≫ (stdSimplex.contraction.{u} (n + 1)).h) ≤
      Λ[n + 1, 0] := by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    have hx := x.property
    rw [mem_horn_iff_notMem_range] at hx ⊢
    obtain ⟨j, hj, hjx⟩ := hx
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    replace hk := (stdSimplex.contraction_h_app_apply (x.val, t) k).symm.trans hk
    split_ifs at hk with h
    · exact hj hk.symm
    · exact hjx ⟨k, hk⟩
  refine leftAnodyneExtensions_of_homotopy (r := stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (.mk' (Subcomplex.lift _ hr) ?_ ?_) ?_
  · rw [← cancel_mono Λ[n + 1, 0].ι]
    simp
  · rw [← cancel_mono Λ[n + 1, 0].ι]
    simp
  · have h : (const (hornVertexZero.{u} n) : Δ[0] ⟶ _) ▷ Δ[1] ≫ Λ[n + 1, 0].ι ▷ Δ[1] =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) := by
      ext : 1 <;> simp [← comp_whiskerRight]
    rw [← cancel_mono Λ[n + 1, 0].ι, Homotopy.mk'_h, Category.assoc, Subcomplex.lift_ι,
      reassoc_of% h, stdSimplex.lift_const_zero_contraction_h]
    simp

/-- Let `S` be a subcomplex of `P` and `Φ` a diagram on `(S ⊗ Δ[n + 1]) ∪ (P ⊗ ∂Δ[n + 1])` in a
quasicategory. Suppose that, over the last vertex of `Δ[n + 1]`, restricting cones from `P` to `S`
is a trivial fibration, and that the inclusion of the vertex `p` of `P` is left anodyne. Then the
restriction of cones over `Φ` to the vertex `(p, 0)` is a trivial fibration. -/
theorem slice.rlp_map_const_unionProd_boundary {n : ℕ} (Φ : (unionProd S ∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (e : P ⟶ (unionProd S ∂Δ[n + 1] : SSet)) (he : e ≫ (unionProd S ∂Δ[n + 1]).ι = prismLast P _)
    (h : (monomorphisms SSet.{u}).rlp (slice.map S.ι (𝟙 C) (by simp) :
      slice (e ≫ Φ) ⟶ slice (S.ι ≫ e ≫ Φ)))
    {p : P _⦋0⦌} (hp : leftAnodyneExtensions (const p : Δ[0] ⟶ P))
    (v : (unionProd S ∂Δ[n + 1] : SSet) _⦋0⦌) (hv : v.val = (p, stdSimplex.obj₀Equiv.symm 0)) :
    (monomorphisms SSet.{u}).rlp (slice.map (const v : Δ[0] ⟶ _) (𝟙 C) (by simp) :
      slice Φ ⟶ slice (const v ≫ Φ)) := by
  have hf : prismLast P n ≫ prismFace S n = e := by
    rw [← cancel_mono (unionProd S ∂Δ[n + 1]).ι, Category.assoc, prismFace_ι,
      prismLast_whiskerLeft_δ_zero, he]
  have h₁ := rlp_map_homOfLE_horn n Φ (slice.rlp_map_unionProd_boundary_ι n (prismFace S n ≫ Φ)
    ((slice.rlp_map_iff_of_eq _ _ (by rw [reassoc_of% hf]) _ _).1 h))
  -- The inclusion of `v` in the union of `S ⊗ Δ[n + 1]` and `P ⊗ Λ[n + 1, 0]`.
  let w : Δ[0] ⟶ (unionProd S Λ[n + 1, 0] : SSet) :=
    const p ≫ lift (𝟙 P) (const (hornVertexZero n)) ≫ unionProd.ι₁ _ _
  have hw : leftAnodyneExtensions w := by
    refine leftAnodyneExtensions.comp_mem _ _ hp (leftAnodyneExtensions.comp_mem _ _ ?_ ?_)
    · have h : lift (𝟙 P) (const (hornVertexZero n)) =
          (fstStdSimplexZeroIso P).inv ≫ P ◁ const (hornVertexZero n) := by
        simp
      rw [h, cancel_left_of_respectsIso leftAnodyneExtensions.{u}]
      exact (leftAnodyneExtensions_const_hornVertexZero n).whiskerLeft P
    · exact MorphismProperty.of_isPushout (unionProd.isPushout S Λ[n + 1, 0])
        ((leftAnodyneExtensions.horn_ι Fin.last_pos).whiskerLeft _)
  have hwv : w ≫ homOfLE (unionProd_horn_le S n) = const v := by
    simp only [w, const_comp]
    exact congrArg const (Subtype.ext hv.symm)
  have h₂ := slice.rlp_map_comp (i := w) (j := homOfLE (unionProd_horn_le S n)) (p := Φ)
    (r := const v ≫ Φ) (by simp) (by simp [← hwv]) (by simp [← hwv]) h₁
    ((slice.map_mem_iff _ _ _).2 (slice.rlp_map_of_leftAnodyneExtensions _ hw))
  simpa only [hwv] using h₂

end prism

end SSet
