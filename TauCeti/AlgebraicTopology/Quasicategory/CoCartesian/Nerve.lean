/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
public import TauCeti.AlgebraicTopology.SimplicialSet.Coskeletal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.CategoryTheory.ComposableArrows.Basic
import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# CoCartesian edges of the nerve of a functor

Let `F : E ⥤ B` be a functor. A morphism `φ : a ⟶ b` of `E` is strongly coCartesian for `F`
(Mathlib's `CategoryTheory.Functor.IsStronglyCocartesian`) when every morphism `a ⟶ b'` lying over
a composite `F φ ≫ g` factors uniquely through `φ` by a morphism lying over `g`. Then the edge of
the nerve given by `φ` is coCartesian for the map of nerves `nerveMap F`
(`CategoryTheory.nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian`). Conversely, a coCartesian
edge of a nerve represents a strongly coCartesian morphism
(`CategoryTheory.nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk`). This is how ordinary
categories fibred over the category of finite pointed sets, such as categories of operators, give
coCartesian edges of simplicial sets over its nerve.

By the horn criterion `SSet.Edge.isCoCartesian_of_hornFilling_zero`, it suffices to fill the horns
`Λ[n + 2, 0]` of the nerve of `E` whose initial edge is `φ` over every `(n + 2)`-simplex of the
nerve of `B`. Nerves are `2`-coskeletal, so horns of dimension at least `4` have unique fillers
(`SSet.existsUnique_horn_extension_of_isCoskeletal`), and a simplex of the nerve of `B` is
determined by its restriction to a horn of dimension at least `3`
(`SSet.IsStrictSegal.hom_ext_of_horn`). For `Λ[2, 0]`, given `φ : a ⟶ b` and `h : a ⟶ c` over
`F φ ≫ g`, the filler is the composable pair `φ, χ` for the factorization `χ` of `h` through `φ`
over `g`. For `Λ[3, 0]`, the three given triangles determine every edge, and the missing face
commutes because two morphisms out of `b` lying over the same morphism agree once they agree after
precomposition with `φ`. This case analysis follows the proof that the nerve of a groupoid is a Kan
complex (`CategoryTheory.nerve.kanComplex`), with the inverse of an isomorphism replaced by the
universal property of `φ`. The converse uses the same two low-dimensional horns: `Λ[2, 0]`
provides the factorization over any prescribed base arrow, and `Λ[3, 0]` makes it unique.

## Main results

* `CategoryTheory.nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian`: the edge of the nerve given
  by a strongly coCartesian morphism is coCartesian for the map of nerves.
* `CategoryTheory.nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk`: a morphism whose edge
  is coCartesian for the map of nerves is strongly coCartesian for the functor.
* `CategoryTheory.nerve.coCartesianFibration_nerveMap_iff`: the map of nerves is a coCartesian
  fibration exactly when the morphisms of the base have strongly coCartesian lifts.
* `CategoryTheory.nerve.exists_isCoCartesian_lift_edgeMk` and
  `CategoryTheory.nerve.exists_isCoCartesian_edgeMk_comp`: for a map `q : Y ⟶ N(C)`, coCartesian
  lifts of the edges of morphisms of `C`, and their composites over composite morphisms.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.4 and Remark 2.4.1.9 (the horn description of
  coCartesian edges).
-/

public section

open CategoryTheory Functor Simplicial SSet

universe v u

namespace CategoryTheory.nerve

variable {E B : Type u} [Category.{v} E] [Category.{v} B] (F : E ⥤ B)

/-- The horn `Λ[2, 0]` in the nerve of `E`, given by its faces `δ 1` and `δ 2 = φ`, has a filler
over the `2`-simplex `z` of the nerve of `B`, when `φ` is strongly coCartesian for `F`. -/
private lemma exists_horn₂₀ {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ]
    (y : (nerve E) _⦋1⦌) (hy : (nerve E).δ 1 y = (nerve E).δ 1 (ComposableArrows.mk₁ φ))
    (z : (nerve B) _⦋2⦌) (hz₁ : (nerve B).δ 1 z = (nerveMap F).app _ y)
    (hz₂ : (nerve B).δ 2 z = (nerveMap F).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ φ)) :
    ∃ x : (nerve E) _⦋2⦌, (nerve E).δ 1 x = y ∧ (nerve E).δ 2 x = ComposableArrows.mk₁ φ ∧
      (nerveMap F).app _ x = z := by
  obtain ⟨a', c, h, rfl⟩ := ComposableArrows.mk₁_surjective y
  obtain ⟨_, _, _, g₁, g₂, rfl⟩ := ComposableArrows.mk₂_surjective z
  -- The edge `h` starts at the source `a` of `φ`.
  obtain rfl : a' = a := congrArg (fun w : ComposableArrows E 0 ↦ w.obj 0) hy
  rw [δ₁_mk₂_eq, nerveMap_app_mk₁] at hz₁
  rw [δ₂_mk₂_eq, nerveMap_app_mk₁] at hz₂
  obtain ⟨rfl, rfl, hg₁⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hz₂)
  cases hg₁
  obtain ⟨_, rfl, hg⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hz₁)
  have hg := eq_of_heq hg
  -- The factorization of `h` through `φ` over `g₂` gives the missing edge.
  have hχ : F.IsHomLift g₂ (IsStronglyCocartesian.map F (F.map φ) φ hg.symm h) := inferInstance
  refine ⟨ComposableArrows.mk₂ φ (IsStronglyCocartesian.map F (F.map φ) φ hg.symm h), ?_,
    δ₂_mk₂_eq _ _, ?_⟩
  · rw [δ₁_mk₂_eq, IsStronglyCocartesian.fac]
  · rw [nerveMap_app_mk₂, isHomLift_iff_map_eq.1 hχ]

/-- The horn `Λ[3, 0]` in the nerve of `E`, given by its faces `δ 1`, `δ 2` and `δ 3`, whose
initial edge is `φ`, has a filler, when `φ` is strongly coCartesian for `F` and the horn lies over
a `3`-simplex `z` of the nerve of `B`. -/
private lemma exists_horn₃₀ {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ]
    (y₁ y₂ y₃ : (nerve E) _⦋2⦌) (h₁₂ : (nerve E).δ 1 y₁ = (nerve E).δ 1 y₂)
    (h₁₃ : (nerve E).δ 2 y₁ = (nerve E).δ 1 y₃) (h₂₃ : (nerve E).δ 2 y₂ = (nerve E).δ 2 y₃)
    (hφ : (nerve E).δ 2 y₃ = ComposableArrows.mk₁ φ) (z : (nerve B) _⦋3⦌)
    (hz₁ : (nerve B).δ 1 z = (nerveMap F).app _ y₁) (hz₂ : (nerve B).δ 2 z = (nerveMap F).app _ y₂)
    (hz₃ : (nerve B).δ 3 z = (nerveMap F).app _ y₃) :
    ∃ x : (nerve E) _⦋3⦌,
      (nerve E).δ 1 x = y₁ ∧ (nerve E).δ 2 x = y₂ ∧ (nerve E).δ 3 x = y₃ := by
  obtain ⟨_, _, _, _, f, g, q, s, rfl, rfl, rfl, hs⟩ :=
    exists_mk₂_of_horn₃₀ y₁ y₂ y₃ h₁₂ h₁₃ h₂₃
  obtain ⟨_, _, _, _, c₀₁, c₁₂, c₂₃, rfl⟩ := ComposableArrows.mk₃_surjective z
  rw [δ₂_mk₂_eq] at hφ
  obtain ⟨rfl, rfl, hf⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hφ)
  have hf := eq_of_heq hf
  subst f
  -- The images in `B` of the edges `s` from `1` to `3` and `g ≫ q` are both the edge `c₁₂ ≫ c₂₃`
  -- of `z`, read on the faces `δ 0` of the faces of `z`.
  have hzs := congrArg ((nerve B).δ 0) hz₂
  have hzg := congrArg ((nerve B).δ 0) hz₃
  have hzq := congrArg ((nerve B).δ 0) hz₁
  rw [δ₂_mk₃_eq, nerveMap_app_mk₂, δ₀_mk₂_eq, δ₀_mk₂_eq] at hzs
  rw [δ₃_mk₃_eq, nerveMap_app_mk₂, δ₀_mk₂_eq, δ₀_mk₂_eq] at hzg
  rw [δ₁_mk₃_eq, nerveMap_app_mk₂, δ₀_mk₂_eq, δ₀_mk₂_eq] at hzq
  obtain ⟨rfl, rfl, hc₁₂⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hzg)
  cases hc₁₂
  obtain ⟨_, rfl, hc₂₃⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hzq)
  cases hc₂₃
  have hc := eq_of_heq (Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 hzs)).2.2
  -- Two morphisms out of `b` over `F s` that agree after `φ` agree, so `s = g ≫ q`.
  have : F.IsHomLift (F.map s) (g ≫ q) := isHomLift_iff_map_eq.2 (by rw [F.map_comp, ← hc])
  obtain rfl : s = g ≫ q := IsStronglyCocartesian.ext F (F.map φ) φ (F.map s) hs
  exact ⟨ComposableArrows.mk₃ φ g q, δ₁_mk₃_eq _ _ _, δ₂_mk₃_eq _ _ _, δ₃_mk₃_eq _ _ _⟩

/-- **Strongly coCartesian morphisms give coCartesian edges of nerves.** If `φ : a ⟶ b` is
strongly coCartesian for `F : E ⥤ B` over `f`, then the edge of the nerve of `E` given by `φ` is
coCartesian for the map of nerves `nerveMap F`. -/
theorem isCoCartesian_edgeMk_of_isStronglyCocartesian {R S : B} {a b : E} (f : R ⟶ S)
    (φ : a ⟶ b) [F.IsStronglyCocartesian f φ] : (edgeMk φ).IsCoCartesian (nerveMap F) := by
  obtain rfl := IsHomLift.domain_eq F f φ
  obtain rfl := IsHomLift.codomain_eq F f φ
  obtain rfl : F.map φ = f := (IsHomLift.eq_of_isHomLift F f φ).symm
  refine Edge.isCoCartesian_of_hornFilling_zero _ _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  -- A simplex whose faces are those of `σ₀` fills `σ₀`.
  have of_faces (x : (nerve E) _⦋n + 2⦌)
      (hx : ∀ j (hj : j ≠ 0), (nerve E).δ j x = SSet.yonedaEquiv (horn.ι 0 j hj ≫ σ₀)) :
      Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm x = σ₀ :=
    horn.hom_ext' fun j hj ↦ by
      rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hx j hj, Equiv.symm_apply_apply]
  -- The faces of `τ` are the images of the faces of `σ₀`.
  have base (j : Fin (n + 3)) (hj : j ≠ 0) : (nerve B).δ j (SSet.yonedaEquiv τ) =
      (nerveMap F).app _ (SSet.yonedaEquiv (horn.ι 0 j hj ≫ σ₀)) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hτ, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  -- Two faces of `σ₀` agree on their common face.
  have compat (j k : Fin (n + 3)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k) :=
    congrArg SSet.yonedaEquiv ((horn.IsCompatible.of_hom σ₀).δ_pred_comp j k hj hk hjk)
  simp only [stdSimplex.yonedaEquiv_δ_comp] at compat
  obtain _ | _ | m := n
  · -- Horns `Λ[2, 0]`: the face `δ 2` is the initial edge `φ`.
    have h₂ : SSet.yonedaEquiv (horn.ι 0 2 (by decide) ≫ σ₀) = (edgeMk φ).edge := by
      rw [horn.edge_two_zero_eq_ι_app, ← NatTrans.comp_app_apply,
        ← SSet.yonedaEquiv_comp, Category.id_comp] at hσ₀
      exact hσ₀
    obtain ⟨x, hx₁, hx₂, hx⟩ := exists_horn₂₀ F φ _
      ((compat 1 2 (by decide) (by decide) (by decide)).trans
        (congrArg ((nerve E).δ 1) (h₂.trans (edgeMk_edge φ)))) _
      (base 1 (by decide)) ((base 2 (by decide)).trans (by rw [h₂, edgeMk_edge]))
    refine ⟨SSet.yonedaEquiv.symm x, of_faces x fun j hj ↦ ?_,
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩
    fin_cases j
    exacts [absurd rfl hj, hx₁, hx₂.trans h₂.symm]
  · -- Horns `Λ[3, 0]`: the edge from `0` to `1` of the face `δ 3` is the initial edge `φ`.
    have h₃ : (nerve E).δ 2 (SSet.yonedaEquiv (horn.ι 0 3 (by decide) ≫ σ₀)) =
        (edgeMk φ).edge := by
      rw [horn.edge_three_zero_eq_ι_app, ← NatTrans.comp_app_apply,
        ← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp] at hσ₀
      exact hσ₀
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_horn₃₀ F φ _ _ _
      (compat 1 2 (by decide) (by decide) (by decide))
      (compat 1 3 (by decide) (by decide) (by decide))
      (compat 2 3 (by decide) (by decide) (by decide)) h₃ _
      (base 1 (by decide)) (base 2 (by decide)) (base 3 (by decide))
    have hσ := of_faces x fun j hj ↦ by
      fin_cases j
      exacts [absurd rfl hj, hx₁, hx₂, hx₃]
    exact ⟨_, hσ, IsStrictSegal.hom_ext_of_horn 0 (by rw [reassoc_of% hσ, hτ])⟩
  · -- Horns of dimension at least `4` are filled since the nerve is `2`-coskeletal, and the
    -- filler lies over `τ` since simplices of the nerve of `B` are determined by horns.
    obtain ⟨σ, hσ, -⟩ := existsUnique_horn_extension_of_isCoskeletal (k := 2) (by omega) 0 σ₀
    exact ⟨σ, hσ, IsStrictSegal.hom_ext_of_horn 0 (by rw [reassoc_of% hσ, hτ])⟩

/-- Cancellation after a coCartesian edge of a nerve follows by filling a `3`-horn. -/
private lemma hom_ext_of_isCoCartesian_edgeMk {a b c : E} (φ : a ⟶ b)
    (hφ : (edgeMk φ).IsCoCartesian (nerveMap F)) (ψ χ : b ⟶ c)
    (hmap : F.map ψ = F.map χ) (hcomp : φ ≫ ψ = φ ≫ χ) : ψ = χ := by
  let c₃ : Edge.CompStruct (edgeMk φ) (edgeMk ψ) (edgeMk (φ ≫ ψ)) :=
    .mk (ComposableArrows.mk₂ φ ψ) (δ₂_mk₂_eq _ _) (δ₀_mk₂_eq _ _) (δ₁_mk₂_eq _ _)
  let c₁ : Edge.CompStruct (edgeMk (φ ≫ ψ)) (edgeMk (𝟙 c)) (edgeMk (φ ≫ ψ)) :=
    .mk (ComposableArrows.mk₂ (φ ≫ ψ) (𝟙 c)) (δ₂_mk₂_eq _ _) (δ₀_mk₂_eq _ _)
      (by rw [δ₁_mk₂_eq, Category.comp_id, edgeMk_edge])
  let c₂ : Edge.CompStruct (edgeMk φ) (edgeMk χ) (edgeMk (φ ≫ ψ)) :=
    .mk (ComposableArrows.mk₂ φ χ) (δ₂_mk₂_eq _ _) (δ₀_mk₂_eq _ _)
      (by rw [δ₁_mk₂_eq, ← hcomp, edgeMk_edge])
  -- `CompStruct.mk` retains its supplied simplex; record the projections before rewriting
  -- the nerve map, whose simplex type is represented by composable arrows.
  have hc₁ : c₁.simplex = ComposableArrows.mk₂ (φ ≫ ψ) (𝟙 c) := rfl
  have hc₂ : c₂.simplex = ComposableArrows.mk₂ φ χ := rfl
  have hc₃ : c₃.simplex = ComposableArrows.mk₂ φ ψ := rfl
  obtain ⟨d, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero (nerveMap F)
    (ComposableArrows.mk₃ (F.map φ) (F.map ψ) (𝟙 (F.obj c))) c₃ c₁ c₂
    (by rw [hc₁, δ₁_mk₃_eq, nerveMap_app_mk₂, F.map_comp, F.map_id])
    (by rw [hc₂, δ₂_mk₃_eq, nerveMap_app_mk₂, Category.comp_id, hmap])
    (by rw [hc₃, δ₃_mk₃_eq, nerveMap_app_mk₂])
    (fun σ₀ hσ₀ hτ ↦ hφ.exists_lift_horn_zero σ₀ hσ₀ _ hτ)
  simpa using (nonempty_compStruct_iff ψ (𝟙 c) χ).1 ⟨d⟩

/-- **CoCartesian edges of nerves give strongly coCartesian morphisms.** If the edge given by
`φ : a ⟶ b` is coCartesian for `nerveMap F`, then `φ` is strongly coCartesian for `F` over any
morphism `f` that it lifts. -/
theorem isStronglyCocartesian_of_isCoCartesian_edgeMk {R S : B} {a b : E} (f : R ⟶ S)
    (φ : a ⟶ b) [F.IsHomLift f φ] (hφ : (edgeMk φ).IsCoCartesian (nerveMap F)) :
    F.IsStronglyCocartesian f φ := by
  obtain rfl := IsHomLift.domain_eq F f φ
  obtain rfl := IsHomLift.codomain_eq F f φ
  obtain rfl : F.map φ = f := (IsHomLift.eq_of_isHomLift F f φ).symm
  refine ⟨fun {c} g ψ hψ ↦ ?_⟩
  obtain ⟨χ, d, hd⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero (nerveMap F)
    (ComposableArrows.mk₂ (F.map φ) g) (edgeMk φ) (edgeMk ψ)
    (by rw [δ₂_mk₂_eq, edgeMk_edge, nerveMap_app_mk₁])
    (by rw [δ₁_mk₂_eq, edgeMk_edge, nerveMap_app_mk₁, isHomLift_iff_map_eq.1 hψ])
    (fun σ₀ hσ₀ hτ ↦ hφ.exists_lift_horn_zero σ₀ hσ₀ _ hτ)
  obtain ⟨χ, rfl⟩ := edgeMk_surjective χ
  have hχ : F.map χ = g := by
    have h := congrArg ((nerve B).δ 0) hd
    rw [← SSet.δ_naturality_apply, d.d₀, edgeMk_edge, nerveMap_app_mk₁, δ₀_mk₂_eq] at h
    exact (Arrow.mk_inj _ _).mp (ComposableArrows.mk₁_eq_mk₁_iff.mp h)
  have hfac := (nonempty_compStruct_iff φ χ ψ).1 ⟨d⟩
  refine ⟨χ, ⟨isHomLift_iff_map_eq.2 hχ, hfac⟩, ?_⟩
  rintro χ' ⟨hχ', hfac'⟩
  exact hom_ext_of_isCoCartesian_edgeMk F φ hφ χ' χ
    ((isHomLift_iff_map_eq.1 hχ').trans hχ.symm) (hfac'.trans hfac.symm)

/-- A strongly coCartesian morphism `φ` with source `x`, over the morphism of an edge `e` of the
nerve of the base, gives a coCartesian edge with source `x` over `e`. -/
lemma exists_isCoCartesian_lift_of_isStronglyCocartesian {x : (nerve E) _⦋0⦌} {t : (nerve B) _⦋0⦌}
    (e : Edge ((nerveMap F).app _ x) t) {b : E} (φ : nerveEquiv x ⟶ b)
    [hφ : F.IsStronglyCocartesian (R := F.obj (nerveEquiv x)) (homEquiv e) φ] :
    ∃ (y : (nerve E) _⦋0⦌) (f : Edge x y),
      f.IsCoCartesian (nerveMap F) ∧ (f.map (nerveMap F)).edge = e.edge := by
  refine ⟨nerveEquiv.symm b, homEquiv.symm φ,
    (isCoCartesian_edgeMk_of_isStronglyCocartesian (R := F.obj (nerveEquiv x)) F
      (homEquiv e) φ).of_edge_eq rfl,
    (Edge.map_edge _ _).trans ((nerveMap_app_mk₁ F φ).trans ?_)⟩
  exact (ComposableArrows.mk₁_eq_mk₁_iff.2 (isHomLift_iff_arrow_mk_eq.1 hφ.toIsHomLift)).trans
    ((mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom e.edge))

/-- **The nerve of a cofibered category is a coCartesian fibration.** The map of nerves of a
functor `F : E ⥤ B` is a coCartesian fibration exactly when every morphism `F.obj x ⟶ t` of `B` has
a strongly coCartesian lift with source `x`. -/
theorem coCartesianFibration_nerveMap_iff : CoCartesianFibration (nerveMap F) ↔
    ∀ {x : E} {t : B} (f : F.obj x ⟶ t), ∃ (y : E) (φ : x ⟶ y), F.IsStronglyCocartesian f φ := by
  refine ⟨fun _ x t f ↦ ?_, fun h ↦ ⟨fun {x t} e ↦ ?_⟩⟩
  · obtain ⟨y, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := nerveMap F)
      (x := nerveEquiv.symm x) (Edge.mk (edgeMk f).edge
        ((edgeMk f).src_eq.trans (nerveMap_app_nerveEquiv_symm F x).symm) (edgeMk f).tgt_eq)
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨φ, rfl⟩ := edgeMk_surjective g
    have : F.IsHomLift f φ := isHomLift_iff_arrow_mk_eq.2 <| ComposableArrows.mk₁_eq_mk₁_iff.1 <|
      (nerveMap_app_mk₁ F φ).symm.trans hge
    exact ⟨y, φ, isStronglyCocartesian_of_isCoCartesian_edgeMk F f φ hg⟩
  · obtain ⟨b, φ, _⟩ := h (x := nerveEquiv x) (homEquiv e)
    exact exists_isCoCartesian_lift_of_isStronglyCocartesian F e φ

/-! ### CoCartesian lifts over the edges of a nerve -/

section Lift

variable {C : Type u} [Category.{v} C] {Y : SSet.{max u v}} {q : Y ⟶ nerve C}

/-- A vertex over the vertex of `a` has a `q`-coCartesian edge over the edge of every morphism
`φ : a ⟶ b`, when `q : Y ⟶ N(C)` is a coCartesian fibration. -/
lemma exists_isCoCartesian_lift_edgeMk [CoCartesianFibration q] {y : Y _⦋0⦌} {a b : C}
    (hy : q.app _ y = nerveEquiv.symm a) (φ : a ⟶ b) :
    ∃ (z : Y _⦋0⦌) (f : Edge y z), f.IsCoCartesian q ∧
      (f.map q).edge = (edgeMk φ).edge ∧ q.app _ z = nerveEquiv.symm b := by
  obtain ⟨z, f, hf, he⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) (x := y)
    ((edgeMk φ).ofEq hy.symm rfl)
  exact ⟨z, f, hf, he, (f.map q).tgt_eq.symm.trans (by rw [he]; exact (edgeMk φ).tgt_eq)⟩

/-- Two composable `q`-coCartesian edges over the edges of `φ` and `ψ` compose to a
`q`-coCartesian edge over the edge of `φ ≫ ψ`, when `q : Y ⟶ N(C)` is an inner fibration. -/
lemma exists_isCoCartesian_edgeMk_comp [InnerFibration q] {y v z : Y _⦋0⦌} {f : Edge y v}
    {g : Edge v z} (hf : f.IsCoCartesian q) (hg : g.IsCoCartesian q) {a b c : C}
    {φ : a ⟶ b} {ψ : b ⟶ c} (hφ : (f.map q).edge = (edgeMk φ).edge)
    (hψ : (g.map q).edge = (edgeMk ψ).edge) :
    ∃ h : Edge y z, h.IsCoCartesian q ∧ (h.map q).edge = (edgeMk (φ ≫ ψ)).edge := by
  have := quasicategory_of_innerFibration q
  obtain ⟨h, ⟨c⟩⟩ := Edge.exists_compStruct f g
  exact ⟨h, hf.of_compStruct hg c, edge_eq_edgeMk_comp_of_compStruct (c.map q) hφ hψ⟩

end Lift

end CategoryTheory.nerve
