/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# Slices and coslices of quasicategories

For a quasicategory `C`, a diagram `p : K ⟶ C` and a monomorphism `j : L ⟶ K`, the restriction
of cones `C_{/p} ⟶ C_{/j ≫ p}` is a right fibration; taking `L` empty, so is the projection
`C_{/p} ⟶ C`, and the slice `C_{/p}` is a quasicategory (Joyal). The same holds dually for
coslices, with left fibrations. These are the special cases, for `S` a point, of the relative
results `SSet.slice.rightFibration_restrictionMap` and `SSet.coslice.leftFibration_restrictionMap`
of `TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice`: for an inner
fibration `p : X ⟶ S`, the relative slice and coslice maps along a monomorphism are right and left
fibrations (HTT Proposition 2.1.2.1). Those are proved through the pushout-join lifting criteria
`SSet.slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout` and
`SSet.coslice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout`.

## Main results

* `SSet.slice.rightFibration_map`, `SSet.slice.rightFibration_π`, `SSet.slice.quasicategory`: for a
  quasicategory `C` and a monomorphism `j : L ⟶ K`, the restriction of cones `C_{/p} ⟶ C_{/j ≫ p}`
  and the projection `C_{/p} ⟶ C` are right fibrations, and `C_{/p}` is a quasicategory;
  `SSet.coslice.leftFibration_map`, `SSet.coslice.leftFibration_π`, `SSet.coslice.quasicategory`
  are the duals for coslices.
* `SSet.slice.hasLift_of_isEquivalence`: the restriction of cones along a monomorphism lifts, with
  prescribed source, every edge whose image in `C` is an equivalence;
  `SSet.slice.hasLift_restrictionMap_of_isEquivalence` is the relative form, for the relative
  slice map of an inner fibration to a quasicategory.
* `SSet.slice.rlp_map_of_leftAnodyneExtensions`: the restriction of cones along a left anodyne
  extension is a trivial fibration; `SSet.coslice.rlp_map_of_rightAnodyneExtensions` is the dual for
  cocones and right anodyne extensions.
* `SSet.slice.hasLiftingProperty_map_horn_ι`: for a simplex `τ : Δ[m] ⟶ C` and `j < m`, the
  restriction of cones `C_{/τ} ⟶ C_{/(Λ[m, j] ⟶ Δ[m] ⟶ C)}` is a trivial fibration; in particular
  (`SSet.slice.hasLiftingProperty_map_δ_one`) so is the restriction `C_{/g} ⟶ C_{/g(0)}` of cones
  over an edge `g` to cones over its source.
* `SSet.rightFibration_sliceModelπ`, `SSet.leftFibration_cosliceModelπ`: for a quasicategory `X`,
  the projections of the slice and coslice cone models of
  `TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model` are right and left fibrations.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.1.2.3, Proposition 2.1.2.1, Corollary 2.1.2.2 and
  Proposition 2.1.2.5.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {K L : SSet.{u}}

/-! ### Slices and coslices of quasicategories -/

variable {C : SSet.{u}}

namespace slice

/-- The restriction of cones for diagrams in a terminal simplicial set is an isomorphism. -/
private lemma isIso_map_terminal_from (p : K ⟶ C) (j : L ⟶ K) :
    IsIso (map j (𝟙 _) (by simp) :
      slice (p ≫ terminal.from C) ⟶ slice (j ≫ p ≫ terminal.from C)) :=
  isIso_of_isTerminal (isTerminal _ terminalIsTerminal) (isTerminal _ terminalIsTerminal) _

/-- For a quasicategory `C`, a diagram `p : K ⟶ C` and a monomorphism `j : L ⟶ K`, the
restriction of cones `C_{/p} ⟶ C_{/j ≫ p}` is a right fibration. It is the relative slice map of
`C ⟶ Δ[0]`, followed by an isomorphism. -/
instance rightFibration_map [Quasicategory C] (p : K ⟶ C) (j : L ⟶ K) [Mono j] :
    RightFibration (map j (𝟙 C) (by simp) : slice p ⟶ slice (j ≫ p)) := by
  have := isIso_map_terminal_from p j
  rw [← restrictionMap_fst j (terminal.from C) p]
  infer_instance

/-- The projection of the slice of a quasicategory is a right fibration. It is the restriction of
cones to the empty diagram, followed by an isomorphism. -/
instance rightFibration_π [Quasicategory C] (p : K ⟶ C) : RightFibration (π p) := by
  have := isIso_π ((⊥ : K.Subcomplex).ι ≫ p) Subcomplex.not_nonempty_bot
  rw [← Category.comp_id (π p),
    ← map_π (q := (⊥ : K.Subcomplex).ι ≫ p) (⊥ : K.Subcomplex).ι (𝟙 C) (by simp)]
  infer_instance

/-- **The slice of a quasicategory is a quasicategory** (Joyal). -/
instance quasicategory [Quasicategory C] (p : K ⟶ C) : Quasicategory (slice p) :=
  quasicategory_of_innerFibration (π p)

open Edge in
/-- For a quasicategory `C`, a diagram `p : K ⟶ C` and a monomorphism `j : L ⟶ K`, **the
restriction of cones `C_{/p} ⟶ C_{/j ≫ p}` lifts, with prescribed source, every edge whose image
in `C` is an equivalence**: a commutative square from `Λ[1, 0] ⟶ Δ[1]` to it has a lift when the
edge of `C` underlying its bottom edge is an equivalence. Through the universal property of the
slice, maps `(Λ[1, 0] ⋆ K) ∪ (Δ[1] ⋆ L) ⟶ C` extend to `Δ[1] ⋆ K` when their edge `Δ[1] ⟶ C` is an
equivalence. -/
theorem hasLift_of_isEquivalence [Quasicategory C] (p : K ⟶ C) (j : L ⟶ K) [Mono j]
    {t : (Λ[1, 0] : SSet) ⟶ slice p} {b : Δ[1] ⟶ slice (j ≫ p)}
    (sq : CommSq t Λ[1, 0].ι (map j (𝟙 C) (by simp)) b)
    (hb : (Edge.mk' (yonedaEquiv (b ≫ π (j ≫ p)))).IsEquivalence) : sq.HasLift :=
  RightFibration.hasLift_of_isEquivalence _ sq
    ((isEquivalence_map_iff_of_rightFibration (π (j ≫ p)) _).1
      ((isEquivalence_iff_of_edge_eq (by rw [map_edge, mk'_edge, mk'_edge, yonedaEquiv_comp])).2
        hb))

open Edge in
/-- For an inner fibration `p : X ⟶ S` to a quasicategory, a diagram `σ : K ⟶ X` and a
monomorphism `j : L ⟶ K`, **the relative slice map
`X_{/σ} ⟶ X_{/j ≫ σ} ×_{S_{/j ≫ σ ≫ p}} S_{/σ ≫ p}` lifts, with prescribed source, every edge
whose image in `X` is an equivalence**: a commutative square from `Λ[1, 0] ⟶ Δ[1]` to it has a
lift when the edge of `X` underlying its bottom edge is an equivalence. This is the relative form
of `SSet.slice.hasLift_of_isEquivalence`: the target of the relative slice map lies over `X` by a
right fibration, a base change of the restriction of cones `S_{/σ ≫ p} ⟶ S_{/j ≫ σ ≫ p}` followed
by the projection `X_{/j ≫ σ} ⟶ X`, and right fibrations reflect equivalences. -/
theorem hasLift_restrictionMap_of_isEquivalence {X S : SSet.{u}} [Quasicategory S] (p : X ⟶ S)
    [InnerFibration p] (σ : K ⟶ X) (j : L ⟶ K) [Mono j] {t : (Λ[1, 0] : SSet) ⟶ slice σ}
    {b : Δ[1] ⟶ pullback (map (𝟙 L) p (by simp) : slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p))
      (map j (𝟙 S) (by simp) : slice (σ ≫ p) ⟶ slice (j ≫ σ ≫ p))}
    (sq : CommSq t Λ[1, 0].ι (restrictionMap j p σ) b)
    (hb : (Edge.mk' (yonedaEquiv (b ≫ pullback.fst _ _ ≫ π (j ≫ σ)))).IsEquivalence) :
    sq.HasLift := by
  have := quasicategory_of_innerFibration p
  let f₁ : slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p) := map (𝟙 L) p (by simp)
  let f₂ : slice (σ ≫ p) ⟶ slice (j ≫ σ ≫ p) := map j (𝟙 S) (by simp)
  have : RightFibration (pullback.fst f₁ f₂) :=
    RightFibration.of_isPullback (IsPullback.of_hasPullback _ _).flip
  have := quasicategory_of_innerFibration (pullback.fst f₁ f₂ ≫ π (j ≫ σ))
  exact RightFibration.hasLift_of_isEquivalence _ sq
    ((isEquivalence_map_iff_of_rightFibration (pullback.fst f₁ f₂ ≫ π (j ≫ σ)) _).1
      ((isEquivalence_iff_of_edge_eq (by rw [map_edge, mk'_edge, mk'_edge, yonedaEquiv_comp])).2
        hb))

/-- For a quasicategory `C` and a left anodyne extension `j : L ⟶ K`, **the restriction of cones
`C_{/p} ⟶ C_{/j ≫ p}` is a trivial fibration**. This is the case `S = Δ[0]` of
`SSet.slice.rlp_restrictionMap`. -/
theorem rlp_map_of_leftAnodyneExtensions [Quasicategory C] (p : K ⟶ C) {j : L ⟶ K}
    (hj : leftAnodyneExtensions j) : (monomorphisms SSet.{u}).rlp
      (map j (𝟙 C) (by simp) : slice p ⟶ slice (j ≫ p)) := by
  have := isIso_map_terminal_from p j
  rw [← restrictionMap_fst j (terminal.from C) p]
  exact MorphismProperty.comp_mem _ _ _ (rlp_restrictionMap j hj _ p) (rlp_of_isIso _ _)

/-- For an inner fibration over a quasicategory and a left anodyne map `k : L ⟶ K`,
if relative cone restriction along `i ≫ k` is a trivial fibration for a diagram `σ`, then
restriction along `i` is a trivial fibration for the induced diagram `k ≫ σ`. -/
theorem rlp_restrictionMap_of_comp {M X S : SSet.{u}} {p : X ⟶ S} {σ : K ⟶ X}
    [Quasicategory S] [InnerFibration p] {i : M ⟶ L}
    {k : L ⟶ K} (hk : leftAnodyneExtensions k)
    (h : (monomorphisms SSet.{u}).rlp (restrictionMap (i ≫ k) p σ)) :
    (monomorphisms SSet.{u}).rlp (restrictionMap i p (k ≫ σ)) := by
  refine rlp_restrictionMap_iff.mpr fun {A B} j _ a b c ha hab hac hbc ↦ ?_
  have hc : join.inr B L ≫ c = k ≫ σ ≫ p := by
    rw [join.inr_comp_eq_of_map_id_comp_eq hac.symm, ← Category.assoc, ha, Category.assoc]
  let r : slice (σ ≫ p) ⟶ slice (k ≫ σ ≫ p) := map k (𝟙 _) (by simp)
  have : IsSplitEpi r := isSplitEpi_of_rlp_monomorphisms
    (rlp_map_of_leftAnodyneExtensions (σ ≫ p) hk)
  let d := homEquiv.symm ⟨c, hc⟩ ≫ section_ r
  have hdr : d ≫ r = homEquiv.symm ⟨c, hc⟩ := by simp [d]
  have hd : join.map (𝟙 B) k ≫ (homEquiv d).val = c := by
    simpa only [r, homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] using
      congrArg (fun F ↦ (homEquiv F).val) hdr
  have compatible : homEquiv.symm ⟨a, ha⟩ ≫ map (𝟙 L) p (q := k ≫ σ ≫ p) (by simp) =
      (j ≫ d) ≫ r := by
    rw [Category.assoc j d r, hdr]
    exact hom_ext (by simp [hac])
  let t := pullback.lift (homEquiv.symm ⟨a, ha⟩) (j ≫ d) compatible
  have := isSplitEpi_of_rlp_monomorphisms (rlp_restrictionMap k hk p σ)
  let e := t ≫ section_ (restrictionMap k p σ)
  have he : e ≫ restrictionMap k p σ = t := by simp [e]
  have he₁ : join.map (𝟙 A) k ≫ (homEquiv e).val = a := by
    rw [← homEquiv_comp_restrictionMap_fst_coe, ← Category.assoc, he, pullback.lift_fst,
      Equiv.apply_symm_apply]
  have he₂ : (homEquiv e).val ≫ p = join.map j (𝟙 K) ≫ (homEquiv d).val := by
    rw [← homEquiv_comp_restrictionMap_snd_coe, ← Category.assoc, he, pullback.lift_snd,
      homEquiv_comp_coe]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := rlp_restrictionMap_iff.mp h j (homEquiv e).val b
    (homEquiv d).val (homEquiv e).property
    (by rw [← Category.id_comp (𝟙 A), join.map_comp_assoc, he₁, hab]) he₂
    (by rw [← Category.id_comp (𝟙 B), join.map_comp_assoc, hd, hbc])
  refine ⟨join.map (𝟙 B) k ≫ l, ?_, ?_, by rw [Category.assoc, hl₃, hd]⟩
  · rw [← he₁, ← hl₁, join.map_id_comp_id_map_assoc]
  · rw [← join.map_comp_assoc, Category.id_comp, hl₂]

variable {m : ℕ} {j : Fin (m + 1)}

/-- For a quasicategory `C`, a simplex `τ : Δ[m] ⟶ C` and `j < m`, **the restriction of cones
`C_{/τ} ⟶ C_{/(Λ[m, j] ⟶ Δ[m] ⟶ C)}` is a trivial fibration**: it has the right lifting property
with respect to every monomorphism `i : X ⟶ Y`. Through the universal property of the slice, this
says that maps `(X ⋆ Δ[m]) ∪ (Y ⋆ Λ[m, j]) ⟶ C` extending `τ` extend to `Y ⋆ Δ[m]`. -/
theorem hasLiftingProperty_map_horn_ι [Quasicategory C] (hj : j < Fin.last m) (τ : Δ[m] ⟶ C)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasLiftingProperty i
      (map Λ[m, j].ι (𝟙 C) (by simp) : slice τ ⟶ slice (Λ[m, j].ι ≫ τ)) :=
  rlp_map_of_leftAnodyneExtensions τ (leftAnodyneExtensions.horn_ι hj) i
    (monomorphisms.infer_property i)

/-- For a quasicategory `C` and an edge `g : Δ[1] ⟶ C` with source `p : Δ[0] ⟶ C`, **the
restriction of cones `C_{/g} ⟶ C_{/p}` to the source of `g` is a trivial fibration**: it has the
right lifting property with respect to every monomorphism. This is the case `m = 1`, `j = 0` of
`SSet.slice.hasLiftingProperty_map_horn_ι`, since the horn `Λ[1, 0]` is the vertex `0` of
`Δ[1]`. -/
theorem hasLiftingProperty_map_δ_one [Quasicategory C] (g : Δ[1] ⟶ C) {p : Δ[0] ⟶ C}
    (h : stdSimplex.δ 1 ≫ g ≫ 𝟙 C = p) {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasLiftingProperty i (map (stdSimplex.δ 1) (𝟙 C) h) := by
  -- The inclusion `e` of `Δ[0]` as the face of `Λ[1, 0]` opposite to the vertex `1` is an
  -- isomorphism, through which restricting to the source factors as restricting to `Λ[1, 0]`.
  let e : Δ[0] ⟶ (Λ[1, 0] : SSet.{u}) := horn.ι 0 1 (by decide)
  have he : e ≫ Λ[1, 0].ι = stdSimplex.δ 1 := horn.ι_ι _ _ _
  have : IsIso e := horn.isIso_ι_one 0 1 (by decide)
  have hmap : map (stdSimplex.δ 1) (𝟙 C) h = map (q := Λ[1, 0].ι ≫ g) Λ[1, 0].ι (𝟙 C) (by simp) ≫
      map e (𝟙 C) (by rw [← h, ← he]; simp) := by
    -- After `map_comp`, the two sides differ only in the restriction maps, equal by `he`.
    rw [map_comp]
    congr 1
  have := hasLiftingProperty_map_horn_ι (Fin.zero_lt_one) g i
  rw [hmap]
  infer_instance

end slice

namespace coslice

/-- The restriction of cocones for diagrams in a terminal simplicial set is an isomorphism. -/
private lemma isIso_map_terminal_from (p : K ⟶ C) (j : L ⟶ K) :
    IsIso (map j (𝟙 _) (by simp) :
      coslice (p ≫ terminal.from C) ⟶ coslice (j ≫ p ≫ terminal.from C)) :=
  isIso_of_isTerminal (isTerminal _ terminalIsTerminal) (isTerminal _ terminalIsTerminal) _

/-- For a quasicategory `C`, a diagram `p : K ⟶ C` and a monomorphism `j : L ⟶ K`, the
restriction of cocones `C_{p/} ⟶ C_{j ≫ p/}` is a left fibration. It is the relative coslice map
of `C ⟶ Δ[0]`, followed by an isomorphism. -/
instance leftFibration_map [Quasicategory C] (p : K ⟶ C) (j : L ⟶ K) [Mono j] :
    LeftFibration (map j (𝟙 C) (by simp) : coslice p ⟶ coslice (j ≫ p)) := by
  have := isIso_map_terminal_from p j
  rw [← restrictionMap_fst j (terminal.from C) p]
  infer_instance

/-- For a quasicategory `C` and a right anodyne extension `j : L ⟶ K`, **the restriction of
cocones `C_{p/} ⟶ C_{j ≫ p/}` is a trivial fibration**. This is the case `S = Δ[0]` of
`SSet.coslice.rlp_restrictionMap`. -/
theorem rlp_map_of_rightAnodyneExtensions [Quasicategory C] (p : K ⟶ C) {j : L ⟶ K}
    (hj : rightAnodyneExtensions j) : (monomorphisms SSet.{u}).rlp
      (map j (𝟙 C) (by simp) : coslice p ⟶ coslice (j ≫ p)) := by
  have := isIso_map_terminal_from p j
  rw [← restrictionMap_fst j (terminal.from C) p]
  exact MorphismProperty.comp_mem _ _ _ (rlp_restrictionMap j hj _ p) (rlp_of_isIso _ _)

/-- The projection of the coslice of a quasicategory is a left fibration. It is the restriction of
cocones to the empty diagram, followed by an isomorphism. -/
instance leftFibration_π [Quasicategory C] (p : K ⟶ C) : LeftFibration (π p) := by
  have := isIso_π ((⊥ : K.Subcomplex).ι ≫ p) Subcomplex.not_nonempty_bot
  rw [← Category.comp_id (π p),
    ← map_π (q := (⊥ : K.Subcomplex).ι ≫ p) (⊥ : K.Subcomplex).ι (𝟙 C) (by simp)]
  infer_instance

/-- **The coslice of a quasicategory is a quasicategory** (Joyal). -/
instance quasicategory [Quasicategory C] (p : K ⟶ C) : Quasicategory (coslice p) :=
  quasicategory_of_innerFibration (π p)

end coslice

namespace join

open MonoidalCategory

variable {X Y : SSet.{u}} [C.Quasicategory]

/-- A map from a join extends across the cylinder on its second factor given any
homotopy of the second factor starting at the restriction of the map. -/
theorem exists_extension_map_id_ι₀ (f : join X Y ⟶ C) (H : Y ⊗ Δ[1] ⟶ C)
    (h : inr X Y ≫ f = ι₀ ≫ H) :
    ∃ b : join X (Y ⊗ Δ[1]) ⟶ C, map (𝟙 X) ι₀ ≫ b = f ∧ inr _ _ ≫ b = H := by
  let s := inl X Y ≫ f
  let t : Y ⟶ coslice s := coslice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₀ (coslice.π s) H :=
    ⟨by rw [coslice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (leftAnodyneExtensions_ι₀ Y).hasLiftingProperty (coslice.π s)
  refine ⟨(coslice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← coslice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← coslice.comp_π, sq.fac_right]

/-- A map from a join extends across the cylinder on its first factor given any
homotopy of the first factor ending at the restriction of the map. -/
theorem exists_extension_map_ι₁_id (f : join X Y ⟶ C) (H : X ⊗ Δ[1] ⟶ C)
    (h : inl X Y ≫ f = ι₁ ≫ H) :
    ∃ a : join (X ⊗ Δ[1]) Y ⟶ C, map ι₁ (𝟙 Y) ≫ a = f ∧ inl _ _ ≫ a = H := by
  let s := inr X Y ≫ f
  let t : X ⟶ slice s := slice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₁ (slice.π s) H :=
    ⟨by rw [slice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (rightAnodyneExtensions_ι₁ X).hasLiftingProperty (slice.π s)
  refine ⟨(slice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← slice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← slice.comp_π, sq.fac_right]

end join

namespace comma

variable {A B : SSet.{u}} (i : A ⟶ B) (b : B _⦋0⦌)

/-- The comma projection is a left fibration when its codomain diagram lands in
a quasicategory. -/
instance leftFibration_π [Quasicategory B] : LeftFibration (π i b) :=
  LeftFibration.of_isPullback (isPullback i b).flip

/-- The comma simplicial set is a quasicategory when both `A` and `B` are. -/
instance quasicategory [Quasicategory A] [Quasicategory B] : Quasicategory (comma i b) :=
  quasicategory_of_innerFibration (π i b)

end comma

/-! ### Cone models of slices and coslices -/

section coneModel

variable {X : SSet.{u}} (x y : X _⦋0⦌)

/-- The cone projection inherits the right fibration structure of the slice. -/
instance rightFibration_sliceModelπ [X.Quasicategory] : RightFibration (sliceModelπ X y) := by
  rw [← Iso.inv_hom_id_assoc (sliceModelIso y) (sliceModelπ X y), sliceModelIso_hom_sliceModelπ]
  infer_instance


/-- The cone projection inherits the left fibration structure of the coslice. -/
instance leftFibration_cosliceModelπ [X.Quasicategory] : LeftFibration (cosliceModelπ X x) := by
  rw [← Iso.inv_hom_id_assoc (cosliceModelIso x) (cosliceModelπ X x),
    cosliceModelIso_hom_cosliceModelπ]
  infer_instance


end coneModel

end SSet
