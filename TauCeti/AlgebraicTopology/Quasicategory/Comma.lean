/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Comma simplicial sets over a quasicategory

For a map `i : A ⟶ B` and a vertex `b` of `B`, the projection
`SSet.comma.π i b : A ×_B B_{b/} ⟶ A` is the base change of `B_{b/} ⟶ B`. Its fibre over a vertex
`a` of `A` is therefore the left mapping space `Hom^L_B(b, i a)`; the inclusion of this fibre is
`SSet.leftMappingSpace.toComma`.

When `B` is a quasicategory, `B_{b/} ⟶ B` is the left fibration corepresented by `b`, and we prove
two properties of the maps `A' ×_B B_{b/} ⟶ A ×_B B_{b/}` induced by a map `a : A' ⟶ A` over `B`.
They are right anodyne when `a` is, since right anodyne maps are stable under base change along
left fibrations. Whether they are weak homotopy equivalences depends only on the equivalence
class of `b`: for an equivalence `e : b ⟶ b'`, the restrictions `B_{b/} ⟵ B_{e/} ⟶ B_{b'/}` are
trivial fibrations over `B`.

## Main declarations

* `SSet.leftMappingSpace.toComma i b h`: for a vertex `a` of `A` with image `y`, the inclusion of
  `Hom^L_B(b, y)` into `A ×_B B_{b/}`, and `SSet.leftMappingSpace.isPullback_toComma`: it is the
  inclusion of the fibre over `a`.
* `SSet.comma.rightAnodyneExtensions_map`: a right anodyne map over a quasicategory induces right
  anodyne maps of comma simplicial sets.
* `SSet.leftMappingSpace.rightAnodyneExtensions_toComma`: if the inclusion of the vertex `a` is
  right anodyne, for instance if `a` is the cone point of `A = K ⋆ Δ[0]`, then so is the inclusion
  of the fibre over `a`.
* `SSet.coslice.rightAnodyneExtensions_toComma`, `SSet.coslice.isWeakHomotopyEquivalence_toComma`:
  for a cocone under `p : K ⟶ C` with associated map `q : K ⋆ Δ[0] ⟶ C`, the inclusion of the left
  mapping space from `x` to its vertex into `(K ⋆ Δ[0]) ×_C C_{x/}` is right anodyne, hence a weak
  homotopy equivalence.
* `SSet.comma.isWeakHomotopyEquivalence_map_iff_of_isEquivalence`: invariance under equivalences
  of `b`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2, Proposition 2.1.2.5 and Proposition 4.1.2.10.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {A A' B : SSet.{u}}

namespace leftMappingSpace

section toComma

variable (i : A ⟶ B) (b : B _⦋0⦌) {a : A _⦋0⦌} {y : B _⦋0⦌} (h : i.app _ a = y)

/-- The inclusion of the left mapping space `Hom^L_B(b, y)` into the comma simplicial set
`A ×_B B_{b/}` as the fibre over a vertex `a` of `A` with image `y`. -/
noncomputable def toComma : (B.leftMappingSpace b y : SSet.{u}) ⟶ comma i b :=
  (comma.isPullback i b).lift (const a)
    (toCosliceModel b y ≫ (cosliceModelIso b).inv ≫
      coslice.map (𝟙 _) (𝟙 B) (by simp [yonedaEquiv_symm_zero])) (by
    rw [Category.assoc, Category.assoc, coslice.map_π, Category.comp_id,
      ← cosliceModelIso_hom_cosliceModelπ, Iso.inv_hom_id_assoc, toCosliceModel_cosliceModelπ,
      const_comp, h])

/-- The left mapping space `Hom^L_B(b, y)` lies over the vertex `a` of `A`. -/
@[reassoc (attr := simp)]
lemma toComma_π : toComma i b h ≫ comma.π i b = const a :=
  (comma.isPullback i b).lift_fst _ _ _

/-- The inclusion of `Hom^L_B(b, y)` into `A ×_B B_{b/}`, followed by the projection to the
coslice `B_{b/}`, is the inclusion into the cone model of the coslice. -/
@[reassoc]
lemma toComma_toCoslice : toComma i b h ≫ comma.toCoslice i b =
    toCosliceModel b y ≫ (cosliceModelIso b).inv ≫
      coslice.map (𝟙 _) (𝟙 B) (by simp [yonedaEquiv_symm_zero]) :=
  (comma.isPullback i b).lift_snd _ _ _

instance mono_toComma : Mono (toComma i b h) :=
  mono_of_mono_fac (toComma_toCoslice i b h)

/-- **The fibre of `A ×_B B_{b/} ⟶ A` over a vertex `a` with image `y` is the left mapping space
`Hom^L_B(b, y)`**. -/
theorem isPullback_toComma :
    IsPullback (toComma i b h)
      (stdSimplex.isTerminalObj₀.from (B.leftMappingSpace b y : SSet.{u}))
      (comma.π i b) (const a : Δ[0] ⟶ A) := by
  refine .of_right ?_ (by simp) (comma.isPullback i b).flip
  rw [const_comp, h, toComma_toCoslice]
  refine (fiber.isPullback (coslice.π (yonedaEquiv.symm b)) y).of_iso (cosliceFiberIso b y)
    (asIso (coslice.map (𝟙 _) (𝟙 B) (by simp [yonedaEquiv_symm_zero])))
    (Iso.refl _) (Iso.refl _) ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ (by simp)
  · simp only [asIso_hom, cosliceFiberIso_hom_toCosliceModel_assoc, Iso.hom_inv_id_assoc]
  · simp only [asIso_hom, Iso.refl_hom, coslice.map_π]

/-- If the inclusion of the vertex `a` into `A` is right anodyne and `B` is a quasicategory, the
inclusion of the fibre `Hom^L_B(b, y)` of `A ×_B B_{b/} ⟶ A` over `a` is right anodyne. -/
theorem rightAnodyneExtensions_toComma [Quasicategory B]
    (ha : rightAnodyneExtensions (const a : Δ[0] ⟶ A)) :
    rightAnodyneExtensions (toComma i b h) :=
  ha.of_isPullback (isPullback_toComma i b h).flip

end toComma

end leftMappingSpace

namespace coslice

variable {C K : SSet.{u}} {p : K ⟶ C}

/-- For a cocone `c` under `p : K ⟶ C` in a quasicategory, with associated map
`q : K ⋆ Δ[0] ⟶ C`, the inclusion of the left mapping space from `x` to the vertex of `c`, as the
fibre of `(K ⋆ Δ[0]) ×_C C_{x/}` over the cone point, is right anodyne. -/
theorem rightAnodyneExtensions_toComma [Quasicategory C] (c : (coslice p) _⦋0⦌)
    (x : C _⦋0⦌) : rightAnodyneExtensions
      (leftMappingSpace.toComma (objEquiv c).val x (objEquiv_coe_app_inr c)) := by
  refine leftMappingSpace.rightAnodyneExtensions_toComma _ _ _ ?_
  rw [← eq_const_yonedaEquiv]
  exact join.rightAnodyneExtensions_inr K

/-- For a cocone `c` under `p : K ⟶ C` in a quasicategory, the simplicial set
`(K ⋆ Δ[0]) ×_C C_{x/}` has the weak homotopy type of the left mapping space from `x` to the vertex
of `c`: the inclusion of the fibre over the cone point is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toComma [Quasicategory C] (c : (coslice p) _⦋0⦌)
    (x : C _⦋0⦌) : IsWeakHomotopyEquivalence
      (leftMappingSpace.toComma (objEquiv c).val x (objEquiv_coe_app_inr c)) :=
  (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_toComma c x)).isWeakHomotopyEquivalence

end coslice

namespace comma

variable {i : A ⟶ B} {i' : A' ⟶ B}

/-- For a right anodyne map `a : A' ⟶ A` over a quasicategory `B`, the induced map
`A' ×_B B_{b/} ⟶ A ×_B B_{b/}` is right anodyne. -/
theorem rightAnodyneExtensions_map [Quasicategory B] (b : B _⦋0⦌) {a : A' ⟶ A}
    (ha : rightAnodyneExtensions a) (h : a ≫ i = i') :
    rightAnodyneExtensions (map a h (b := b)) :=
  ha.of_isPullback (isPullback_map a h)

-- The comparison for an arbitrary pair of pullback squares. Later we apply it both
-- to the defining square of a comma object and to a change of indexing shape.
private lemma isWeakHomotopyEquivalence_iff_pullback_map_of_rlp {E X : SSet.{u}}
    {P P' : SSet.{u}} {π : X ⟶ B} {l : P ⟶ A} {r : P ⟶ X}
    {l' : P' ⟶ A'} {r' : P' ⟶ X} (s : IsPullback l r i π) (s' : IsPullback l' r' i' π)
    {t : E ⟶ X} (ht : (monomorphisms SSet.{u}).rlp t) {ρ : E ⟶ B} (hρ : t ≫ π = ρ)
    (a : A' ⟶ A) (h : a ≫ i = i') {f : P' ⟶ P} (hl : f ≫ l = l' ≫ a) (hr : f ≫ r = r') :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence
      (pullback.map i' ρ i ρ a (𝟙 E) (𝟙 B) (by simp [h]) (by simp)) := by
  let T {Y Z : SSet.{u}} {j : Y ⟶ B} {u : Z ⟶ Y} {v : Z ⟶ X} (σ : IsPullback u v j π) :=
    σ.lift (pullback.fst j ρ) (pullback.snd _ _ ≫ t)
      (by rw [pullback.condition, Category.assoc, hρ])
  have hT {Y Z : SSet.{u}} {j : Y ⟶ B} {u : Z ⟶ Y} {v : Z ⟶ X} (σ : IsPullback u v j π) :
      IsWeakHomotopyEquivalence (T σ) := by
    have sq : IsPullback (pullback.snd j ρ) (T σ) t v := by
      refine .of_bot ?_ (σ.lift_snd _ _ _).symm σ.flip
      rw [hρ, IsPullback.lift_fst]
      exact (IsPullback.of_hasPullback j ρ).flip
    exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback sq ht)
  let m := pullback.map i' ρ i ρ a (𝟙 E) (𝟙 B) (by simp [h]) (by simp)
  have sq : T s' ≫ f = m ≫ T s :=
    s.hom_ext (by simp [m, T, hl]) (by simp [m, T, hr])
  have := hT s'
  have := hT s
  constructor
  · intro _
    have : IsWeakHomotopyEquivalence (m ≫ T s) := sq ▸ inferInstance
    exact .of_postcomp _ (T s)
  · intro _
    have : IsWeakHomotopyEquivalence (T s' ≫ f) := sq ▸ inferInstance
    exact .of_precomp (T s') _

/-- For a trivial fibration `t : E ⟶ B_{b/}`, the induced map of comma simplicial sets under `b` is
a weak homotopy equivalence exactly when the induced map of base changes of `E` is. -/
lemma isWeakHomotopyEquivalence_map_iff_of_rlp {b : B _⦋0⦌} {E : SSet.{u}}
    {t : E ⟶ coslice (const b : Δ[0] ⟶ B)} (ht : (monomorphisms SSet.{u}).rlp t) {ρ : E ⟶ B}
    (hρ : t ≫ coslice.π _ = ρ) (a : A' ⟶ A) (h : a ≫ i = i') :
    IsWeakHomotopyEquivalence (map a h (b := b)) ↔ IsWeakHomotopyEquivalence
      (pullback.map i' ρ i ρ a (𝟙 E) (𝟙 B) (by simp [h]) (by simp)) :=
  isWeakHomotopyEquivalence_iff_pullback_map_of_rlp (isPullback i b) (isPullback i' b)
    ht hρ a h (map_π _ _) (map_toCoslice _ _)

/-- A universal arrow from `x` to `G` identifies the two tests for preservation of a
colimit by mapping out. The test in the source of `G` uses the vertex underlying the
universal arrow. The test in the target uses `x` and the diagram composed with `G`. -/
theorem isWeakHomotopyEquivalence_map_iff_of_isInitialVertex {C : SSet.{u}}
    [Quasicategory C]
    (G : B ⟶ C) {x : C _⦋0⦌} {u : (comma G x) _⦋0⦌}
    (hu : (comma G x).IsInitialVertex u) (a : A' ⟶ A) (h : a ≫ i = i') :
    IsWeakHomotopyEquivalence (map a h (b := (π G x).app _ u)) ↔
      IsWeakHomotopyEquivalence (map (i := i ≫ G) (i' := i' ≫ G) a
        (by rw [← Category.assoc, h]) (b := x)) := by
  have hπ : 𝟙 Δ[0] ≫ yonedaEquiv.symm u ≫ π G x = const ((π G x).app _ u) := by simp
  refine (isWeakHomotopyEquivalence_map_iff_of_rlp
    (coslice.rlp_map_of_leftFibration (π G x) _ hπ) (coslice.map_π _ _ hπ) a h).trans ?_
  symm
  refine isWeakHomotopyEquivalence_iff_pullback_map_of_rlp
    (isPullback_map i (i := G) rfl) (isPullback_map i' (i := G) rfl)
    ((isInitialVertex_iff_rlp_monomorphisms_π u).1 hu) rfl a h (map_π _ _) ?_
  rw [map_comp]
  simp only [h]

/-- **Invariance of comma simplicial sets under equivalence.** Let `e : b ⟶ b'` be an equivalence
of a quasicategory `B`. A map `a : A' ⟶ A` over `B` induces a weak homotopy equivalence
`A' ×_B B_{b/} ⟶ A ×_B B_{b/}` exactly when it induces a weak homotopy equivalence
`A' ×_B B_{b'/} ⟶ A ×_B B_{b'/}`. -/
theorem isWeakHomotopyEquivalence_map_iff_of_isEquivalence [Quasicategory B] {b b' : B _⦋0⦌}
    {e : Edge b b'} (he : e.IsEquivalence) (a : A' ⟶ A) (h : a ≫ i = i') :
    IsWeakHomotopyEquivalence (map a h (b := b)) ↔
      IsWeakHomotopyEquivalence (map a h (b := b')) := by
  -- Compare both coslices with the coslice under `e`.
  let q : Δ[1] ⟶ B := yonedaEquiv.symm e.edge
  have h₀ : stdSimplex.δ 1 ≫ q = const b := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]
  have h₁ : stdSimplex.δ 0 ≫ q = const b' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]
  have ht₀ : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 1) (𝟙 B) (by simp [h₀]) :
      coslice q ⟶ coslice (const b)) :=
    (coslice.map_mem_iff _ _ _).2 ((Edge.isEquivalence_iff_rlp_coslice_map e).1 he)
  have ht₁ : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 0) (𝟙 B) (by simp [h₁]) :
      coslice q ⟶ coslice (const b')) :=
    (coslice.map_mem_iff _ _ _).2 (coslice.rlp_map_of_rightAnodyneExtensions q
      rightAnodyneExtensions.δ_one_zero)
  exact (isWeakHomotopyEquivalence_map_iff_of_rlp ht₀
    ((coslice.map_π _ _ _).trans (Category.comp_id _)) a h).trans
    (isWeakHomotopyEquivalence_map_iff_of_rlp ht₁
      ((coslice.map_π _ _ _).trans (Category.comp_id _)) a h).symm

end comma

end SSet
