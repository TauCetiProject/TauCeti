/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InfinitesimalPoints
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Lie charts of a commutative group scheme with an action of a ring

Let `G` be a commutative group scheme over `S` with an action `ρ : O →+* End (CommGrp.mk G)` of a
ring `O`, given as in `TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange`, and `s : Spec B ⟶ S`
a point. A *Lie chart* of `G` over `s` with matrices `m a` (for `a : O`) is an open
`U` of `G` with étale coordinates `z` on it, such that for every ring homomorphism `φ : B ⟶ C`
the unit point of `G` over `Spec.map φ ≫ s` factors through `U`, and on points infinitesimal for a
surjective `ψ : C ⟶ C'` whose kernel has square zero the coordinates relative to the unit `dz`
are additive, `dz (y * x) = dz y + dz x`, and the action is linear,
`dz (ρ a y) = φ (m a) *ᵥ dz y`. These are the coordinates in which the Lie algebra of `G` and the
action of `O` on it are read on points with values in square-zero extensions.

The existence of Lie charts over a local ring rests on universal infinitesimal points: over the
trivial square-zero extension `B ⊕ B ^ (n ⊕ n)` there are two infinitesimal points whose
coordinates are the basis vectors, and every pair of infinitesimal points with values in a
square-zero extension of a `B`-algebra is pulled back from them. The coordinates of `ρ a (y * x)`
are therefore linear forms over `B` in those of `y` and `x`.

## Main definitions

* `TauCeti.GroupScheme.IsLieChart`: étale coordinates `z` on an open `U` of a commutative group
  scheme with an action `ρ` of `O`, forming a Lie chart over `s : Spec B ⟶ S` with the matrices
  `m a`.

## Main results

* `TauCeti.GroupScheme.comp_mem_infinitesimalPoints`,
  `TauCeti.GroupScheme.unitCoordinates_comp`: infinitesimal points and their coordinates
  relative to the unit are compatible with change of rings.
* `TauCeti.GroupScheme.IsLieChart.specMap_comp`: a Lie chart over `s` is a Lie chart over
  `Spec.map φ ≫ s` with the matrices `φ (m a)`.
* `TauCeti.GroupScheme.exists_isLieChart`: a commutative group scheme with an action of `O`, smooth
  of relative dimension `g`, has a Lie chart with `g` coordinates over every point with values in
  a local ring.

## References

* Compare `New.IsLieChart` and `New.exists_isLieChart` in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* M. Demazure, P. Gabriel, *Groupes algébriques*, Tome I, Chapitre II, §4 (the Lie algebra of a
  group scheme, read on points with values in dual numbers); SGA 3, Exposé II.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

open scoped Matrix

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} {C C' : CommRingCat.{u}} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

section Change

variable [MonObj G]

/-- The unit point is compatible with change of base points: its restriction along a morphism
`q` over `S` is the unit point. -/
theorem one_left_eq_comp_one_left {D : CommRingCat.{u}} {t' : Spec D ⟶ S}
    (q : Over.mk t' ⟶ Over.mk t) :
    (1 : Over.mk t' ⟶ G).left = q.left ≫ (1 : Over.mk t ⟶ G).left := by
  rw [← Over.comp_left, MonObj.comp_one]

/-- **Change of rings for coordinates relative to the unit.** For a morphism `q` over `S` induced
by a ring homomorphism `χ : C ⟶ D`, the coordinates relative to the unit of the restriction
`q ≫ y` are the images under `χ` of those of `y`, when `y` and the unit point factor through the
domain of the functions. -/
theorem unitCoordinates_comp {n : Type*} {U : G.left.Opens} (z : n → Γ(G.left, U))
    {y : Over.mk t ⟶ G} (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) (hyU : y.left ⁻¹ᵁ U = ⊤)
    {D : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) :
    unitCoordinates z (q ≫ y) = χ ∘ unitCoordinates z y := by
  funext i
  simp only [unitCoordinates_apply, Function.comp_apply, map_sub, Over.comp_left,
    one_left_eq_comp_one_left q, hq, Scheme.Hom.sectionValue_specMap_comp _ χ hU,
    Scheme.Hom.sectionValue_specMap_comp _ χ hyU]

end Change

section Group

variable [GrpObj G]

/-- **Change of rings for infinitesimal points.** Let `y` be infinitesimal for `ψ : C ⟶ C'` and
`q` a morphism over `S` induced by a ring homomorphism `χ : C ⟶ D`. If `ψ' : D ⟶ E` and
`κ : C' ⟶ E` satisfy `χ ≫ ψ' = ψ ≫ κ`, the restriction `q ≫ y` is infinitesimal for `ψ'`. -/
theorem comp_mem_infinitesimalPoints {y : Over.mk t ⟶ G} (hy : y ∈ infinitesimalPoints G ψ t)
    {D E : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) {ψ' : D ⟶ E} (κ : C' ⟶ E) (h : χ ≫ ψ' = ψ ≫ κ) :
    q ≫ y ∈ infinitesimalPoints G ψ' t' := by
  rw [mem_infinitesimalPoints_iff_left] at hy ⊢
  rw [one_left_eq_comp_one_left q, Over.comp_left, hq, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, h, Spec.map_comp_assoc, Spec.map_comp_assoc, hy]

/-- The image of an infinitesimal point under a homomorphism of group schemes is infinitesimal. -/
theorem comp_mem_infinitesimalPoints_of_isMonHom {H : Over S} [GrpObj H] {y : Over.mk t ⟶ G}
    (hy : y ∈ infinitesimalPoints G ψ t) (f : G ⟶ H) [IsMonHom f] :
    y ≫ f ∈ infinitesimalPoints H ψ t := by
  rw [mem_infinitesimalPoints_iff] at hy ⊢
  rw [← Category.assoc, hy, MonObj.one_comp]

end Group

/-! ### Lie charts -/

section LieChart

variable (G) [GrpObj G] [IsCommMonObj G] {O : Type*} [Ring O] (ρ : O →+* End (CommGrp.mk G))
  {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- **Lie charts.** Let `G` be a commutative group scheme over `S` with an action
`ρ : O →+* End (CommGrp.mk G)` of a ring `O`, and `s : Spec B ⟶ S`. Regular functions `z` on an
open `U` of `G` form a *Lie chart* over `s` with the matrices `m a` (for `a : O`) if the `z i`
are étale coordinates on `U`, and for every ring homomorphism `φ : B ⟶ C` the unit point over
`Spec.map φ ≫ s` factors through `U`, and on points infinitesimal for a surjective
`ψ : C ⟶ C'` whose kernel has square zero, the coordinates relative to the unit `dz` satisfy
`dz (y * x) = dz y + dz x` and `dz (ρ a y) = φ (m a) *ᵥ dz y`. -/
structure IsLieChart (s : Spec B ⟶ S) (U : G.left.Opens) (z : n → Γ(G.left, U))
    (m : O → Matrix n n B) : Prop where
  /-- The `z i` are étale coordinates on `U`. -/
  isEtaleCoordinates : G.hom.IsEtaleCoordinates U z
  /-- The unit point over `Spec.map φ ≫ s` factors through `U`. -/
  preimage_one_eq_top ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C) :
    (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤
  /-- The coordinates relative to the unit are additive on infinitesimal points. -/
  unitCoordinates_mul ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
        ∀ x ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
          unitCoordinates z (y * x) = unitCoordinates z y + unitCoordinates z x
  /-- The action of `a : O` on the coordinates of infinitesimal points is the matrix `φ (m a)`. -/
  unitCoordinates_comp_smul ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s), ∀ a : O,
        unitCoordinates z (y ≫ (ρ a).asHom.hom.hom.hom) = (m a).map φ *ᵥ unitCoordinates z y

variable {G ρ}

/-- **Base change of Lie charts.** A Lie chart over `s : Spec B ⟶ S` with the matrices `m a` is a
Lie chart over `Spec.map φ ≫ s` with the matrices `φ (m a)`, for every `φ : B ⟶ C`. -/
theorem IsLieChart.specMap_comp {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) (φ : B ⟶ C) :
    IsLieChart G ρ (Spec.map φ ≫ s) U z fun a ↦ (m a).map φ where
  isEtaleCoordinates := h.isEtaleCoordinates
  preimage_one_eq_top D φ' := by
    have := h.preimage_one_eq_top (φ ≫ φ')
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_mul D D' φ' ψ hψ hker := by
    have := h.unitCoordinates_mul (φ ≫ φ') ψ hψ hker
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_comp_smul D D' φ' ψ hψ hker y hy a := by
    have := h.unitCoordinates_comp_smul (φ ≫ φ') ψ hψ hker
    rw [Spec.map_comp_assoc] at this
    rw [this y hy a, Matrix.map_map]
    rfl

end LieChart

/-! ### Existence of Lie charts -/

section Existence

/-- `Spec.map ψ` is surjective for a surjective ring homomorphism `ψ` whose kernel has square
zero. -/
private theorem surjective_specMap_of_ker_sq_eq_bot (hψ : Function.Surjective ψ)
    (hker : RingHom.ker ψ.hom ^ 2 = ⊥) : Surjective (Spec.map ψ) :=
  have := (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff ψ hψ).2
    (by rwa [← pow_two])
  inferInstance

variable {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- Sending the basis vectors of `B ^ (n ⊕ n)` to elements `L j` of the square-zero kernel of
`ψ` defines a ring homomorphism `χ` from the trivial square-zero extension `B ⊕ B ^ (n ⊕ n)` to
`C`, extending `φ : B ⟶ C`. -/
private lemma exists_trivSqZeroExt_hom (φ : B ⟶ C) (ψ : C ⟶ C')
    (hker : RingHom.ker ψ.hom ^ 2 = ⊥) (L : n ⊕ n → C) (hL : ∀ j, ψ (L j) = 0) :
    ∃ χ : CommRingCat.of (TrivSqZeroExt B (n ⊕ n → B)) ⟶ C,
      CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B)) ≫ χ = φ ∧
      χ ≫ ψ = CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (n ⊕ n → B)).toRingHom ≫ φ ≫ ψ ∧
      ∀ e, χ e = φ e.fst + ∑ j, φ (e.snd j) * L j := by
  let := φ.hom.toAlgebra
  let g : (n ⊕ n → B) →ₗ[B] C := Fintype.linearCombination B L
  have hg (v : n ⊕ n → B) : g v = ∑ j, φ (v j) * L j := by
    simp [g, Fintype.linearCombination_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hgker (v : n ⊕ n → B) : ψ (g v) = 0 := by simp [hg, hL]
  have hmul (v w : n ⊕ n → B) : g v * g w = 0 := by
    have : g v * g w ∈ RingHom.ker ψ.hom ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul (hgker v) (hgker w)
    simpa [hker] using this
  refine ⟨CommRingCat.ofHom (TrivSqZeroExt.lift (Algebra.ofId B C) g hmul
    (fun r v ↦ by rw [map_smul, Algebra.smul_def]; rfl)
    (fun r v ↦ by rw [op_smul_eq_smul, map_smul, Algebra.smul_def, mul_comm]; rfl)).toRingHom,
    ?_, ?_, fun e ↦ ?_⟩
  · ext b
    simp [RingHom.algebraMap_toAlgebra]
  · ext e
    simp [TrivSqZeroExt.lift_def, hgker, RingHom.algebraMap_toAlgebra]
  · simp [TrivSqZeroExt.lift_def, hg, RingHom.algebraMap_toAlgebra]

variable [GrpObj G]

/-- **Universal infinitesimal points.** Let `z` be étale coordinates on an open `U` of a group
scheme `G` through which the unit point over every `Spec.map φ ≫ s` factors, and `f` an
endomorphism of `G`. There are elements `b i j` of `B` such that for every `φ : B ⟶ C`, every
surjective `ψ : C ⟶ C'` with kernel of square zero and points `y`, `x` infinitesimal for `ψ`, the
coordinates relative to the unit of `f (y * x)` are the linear forms `∑ j, φ (b i j) * L j` in
the coordinates `L` of `y` and `x`. -/
private lemma exists_unitCoordinates_mul_comp_eq {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (hU : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤)
    (f : G ⟶ G) [IsMonHom f] :
    ∃ b : n → n ⊕ n → B, ∀ ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C'),
      Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
        ∀ x ∈ infinitesimalPoints G ψ (Spec.map φ ≫ s),
          unitCoordinates z ((y * x) ≫ f) =
            fun i ↦ ∑ j, φ (b i j) * Sum.elim (unitCoordinates z y) (unitCoordinates z x) j := by
  classical
  let ε := CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n ⊕ n → B))
  let π := CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (n ⊕ n → B)).toRingHom
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq B _
  have := surjective_specMap_of_ker_sq_eq_bot hπ hπker
  -- The universal infinitesimal points, whose coordinates are basis vectors of `B ^ (n ⊕ n)`.
  have hex (k : n → n ⊕ n) : ∃ Y : Over.mk (Spec.map ε ≫ s) ⟶ G,
      Y ∈ infinitesimalPoints G π (Spec.map ε ≫ s) ∧
        unitCoordinates z Y = fun i ↦ TrivSqZeroExt.inr (Pi.single (k i) 1) :=
    (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq hz hπ hπker (hU ε) _
      fun i ↦ by simp [π]).exists
  choose Y hY hYz using hex
  have hW := comp_mem_infinitesimalPoints_of_isMonHom
    ((infinitesimalPoints G π _).mul_mem (hY Sum.inl) (hY Sum.inr)) f
  have hWU := preimage_left_eq_top_of_mem_infinitesimalPoints (hU ε) hW
  refine ⟨fun i ↦ (unitCoordinates z ((Y Sum.inl * Y Sum.inr) ≫ f) i).snd,
    fun C C' φ ψ hψ hψker y hy x hx ↦ ?_⟩
  have := surjective_specMap_of_ker_sq_eq_bot hψ hψker
  have hker {w : Over.mk (Spec.map φ ≫ s) ⟶ G} (hw : w ∈ infinitesimalPoints G ψ _) (i : n) :=
    unitCoordinates_mem_ker z (hU φ) (preimage_left_eq_top_of_mem_infinitesimalPoints (hU φ) hw)
      hw i
  obtain ⟨χ, hχε, hχπ, hχ⟩ := exists_trivSqZeroExt_hom φ ψ hψker
    (Sum.elim (unitCoordinates z y) (unitCoordinates z x)) fun j ↦ by
      cases j with
      | inl i => exact hker hy i
      | inr i => exact hker hx i
  let q : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk (Spec.map ε ≫ s) :=
    Over.homMk (Spec.map χ) (by
      change Spec.map χ ≫ Spec.map ε ≫ s = _
      rw [← Spec.map_comp_assoc]
      exact congrArg (Spec.map · ≫ s) hχε)
  -- `q` pulls the universal points back to `y` and `x`, as coordinates determine such points.
  have hpull (k : n → n ⊕ n) {w : Over.mk (Spec.map φ ≫ s) ⟶ G}
      (hw : w ∈ infinitesimalPoints G ψ _)
      (hwk : unitCoordinates z w = Sum.elim (unitCoordinates z y) (unitCoordinates z x) ∘ k) :
      q ≫ Y k = w := by
    refine (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq hz hψ hψker (hU φ) _
      (hker hw)).unique ⟨comp_mem_infinitesimalPoints (hY k) q rfl (φ ≫ ψ) hχπ, ?_⟩ ⟨hw, rfl⟩
    rw [unitCoordinates_comp z (hU ε)
      (preimage_left_eq_top_of_mem_infinitesimalPoints (hU ε) (hY k)) q rfl, hYz, hwk]
    funext i
    simp [hχ, Pi.single_apply]
  have e : (y * x) ≫ f = q ≫ (Y Sum.inl * Y Sum.inr) ≫ f := by
    rw [← Category.assoc, MonObj.comp_mul, hpull Sum.inl hy rfl, hpull Sum.inr hx rfl]
  rw [e, unitCoordinates_comp z (hU ε) hWU q rfl]
  funext i
  have hfst : (unitCoordinates z ((Y Sum.inl * Y Sum.inr) ≫ f) i).fst = 0 :=
    unitCoordinates_mem_ker z (hU ε) hWU hW i
  simp [hχ, hfst]

/-- **Existence of Lie charts.** Let `G` be a commutative group scheme over `S`, smooth of
relative dimension `g`, with an action `ρ : O →+* End (CommGrp.mk G)` of a ring `O`, and
`s : Spec B ⟶ S` a point with values in a local ring `B`. There are an open `U` of `G`, regular
functions `z₁, …, z_g` on `U` and matrices `m a` over `B` forming a Lie chart over `s`; by
`TauCeti.GroupScheme.IsLieChart.specMap_comp` they form a Lie chart over every
`Spec.map φ ≫ s` with the matrices `φ (m a)`. -/
theorem exists_isLieChart (G : Over S) [GrpObj G] [IsCommMonObj G] {O : Type*} [Ring O]
    (ρ : O →+* End (CommGrp.mk G)) (g : ℕ) [SmoothOfRelativeDimension g G.hom]
    [IsLocalRing B] (s : Spec B ⟶ S) :
    ∃ (U : G.left.Opens) (z : ULift.{u} (Fin g) → Γ(G.left, U))
      (m : O → Matrix (ULift.{u} (Fin g)) (ULift.{u} (Fin g)) B), IsLieChart G ρ s U z m := by
  obtain ⟨U, z, -, hx, hz⟩ := SmoothOfRelativeDimension.exists_isEtaleCoordinates G.hom g
    ((1 : Over.mk s ⟶ G).left (IsLocalRing.closedPoint B))
  have hU ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C) :
      (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤ := by
    rw [one_left_eq_comp_one_left
      (Over.homMk (U := Over.mk (Spec.map φ ≫ s)) (V := Over.mk s) (Spec.map φ) rfl),
      Scheme.Hom.comp_preimage, Scheme.preimage_eq_top_of_closedPoint_mem _ hx,
      Scheme.Hom.preimage_top]
  obtain ⟨b, hb⟩ := exists_unitCoordinates_mul_comp_eq hz hU (𝟙 G)
  choose c hc using fun a : O ↦ exists_unitCoordinates_mul_comp_eq hz hU (ρ a).asHom.hom.hom.hom
  refine ⟨U, z, fun a ↦ Matrix.of fun i j ↦ c a i (Sum.inl j), hz, hU, ?_, ?_⟩
  · -- The linear form for `f = 𝟙` at `(y, x)` is the sum of those at `(y, 1)` and `(1, x)`.
    intro C C' φ ψ hψ hker y hy x hx
    have h₁ := hb φ ψ hψ hker y hy x hx
    have h₂ := hb φ ψ hψ hker y hy 1 (one_mem _)
    have h₃ := hb φ ψ hψ hker 1 (one_mem _) x hx
    simp only [Category.comp_id, _root_.mul_one, _root_.one_mul, unitCoordinates_one] at h₁ h₂ h₃
    funext i
    rw [congrFun h₁ i, Pi.add_apply, congrFun h₂ i, congrFun h₃ i]
    simp [Fintype.sum_sum_type]
  · -- Take `x = 1`: only the coefficients of the coordinates of `y` remain.
    intro C C' φ ψ hψ hker y hy a
    have h := hc a φ ψ hψ hker y hy 1 (one_mem _)
    simp only [_root_.mul_one, unitCoordinates_one] at h
    rw [h]
    funext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end Existence

end TauCeti.GroupScheme
