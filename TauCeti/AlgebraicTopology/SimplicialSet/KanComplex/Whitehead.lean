/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.GraphFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Whitehead's theorem for Kan complexes

A map `f : X ⟶ Y` of Kan complexes is a weak homotopy equivalence, in the sense of
`SSet.IsWeakHomotopyEquivalence`, exactly when it induces a bijection on connected components and
bijections `π (n + 1) X x ⟶ π (n + 1) Y (f x)` of the combinatorial homotopy groups at every vertex
`x` of `X` (`SSet.isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map`). The weak
homotopy equivalences between Kan complexes are the simplicial homotopy equivalences
(`SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse`), so this is the combinatorial form
of Whitehead's theorem.

The proof rests on the invariance of the homotopy-group condition under homotopy. Let
`H : X ⊗ Δ[1] ⟶ Y` be a homotopy from `g₀` to `g₁`, with `Y` a Kan complex. Then `g₀` induces
a bijection on the homotopy classes of pointed simplices at a vertex `x` exactly when `g₁` does
(`SSet.KanComplex.π.bijective_map_iff_of_homotopy`). Indeed `H` is adjoint to a map
`X ⟶ Fun(Δ[1], Y)` whose composites with the restrictions to the two vertices of `Δ[1]` are `g₀`
and `g₁`, and these restrictions are trivial fibrations, which induce bijections on homotopy
classes (`SSet.KanComplex.π.bijective_map_of_rlp_monomorphisms`).

* If `f` is a weak homotopy equivalence it has a homotopy inverse `g`, and by homotopy invariance
  `f ≫ g` and `g ≫ f` induce bijections like the identities, so `f` does.
* Conversely, factor the graph of `f` through a common replacement `T` of `X` and `Y`: a trivial
  fibration `a : T ⟶ X` with an anodyne section `i`, and a Kan fibration `b : T ⟶ Y` with
  `i ≫ b = f`. A vertex `t` of `T` lies on another section `i'` of `a`, homotopic to `i`, so
  `i' ≫ b` is homotopic to `f` and `b` induces bijections at `t`. By the homotopy-group criterion
  for trivial fibrations, `b` is a trivial fibration, and so `f = i ≫ b` is a weak homotopy
  equivalence.

## Main declarations

* `SSet.KanComplex.π.bijective_map_iff_of_homotopy`: homotopic maps into a Kan complex induce
  bijections on homotopy classes at the same vertices.
* `SSet.KanComplex.π.bijective_map_of_isWeakHomotopyEquivalence`: a weak homotopy equivalence of
  Kan complexes induces bijections on homotopy classes in every degree and at every vertex.
* `SSet.isWeakHomotopyEquivalence_of_bijective_mapπ₀_of_bijective_π_map`: the converse.
* `SSet.isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map`: Whitehead's theorem
  for Kan complexes.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter I, §7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed BraidedCategory
  HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

namespace KanComplex.π

variable {X Y Z : SSet.{u}} {n : ℕ}

/-- Two equal maps induce simultaneously bijective maps on homotopy classes, whatever names are
given to their values at the base vertex. -/
private lemma bijective_map_congr {φ ψ : X ⟶ Y} (e : φ = ψ) {x : X _⦋0⦌} {y y' : Y _⦋0⦌}
    (hφ : φ.app _ x = y) (hψ : ψ.app _ x = y') :
    Function.Bijective (π.map (n := n) φ hφ) ↔ Function.Bijective (π.map (n := n) ψ hψ) := by
  subst e hφ hψ
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
private lemma map_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (hy : f.app _ x = y) (hz : g.app _ y = z) (hfg : (f ≫ g).app _ x = z) :
    π.map (n := n) (f ≫ g) hfg = π.map g hz ∘ π.map f hy :=
  funext fun a ↦ (map_map f hy g hz a).symm

/-- The identity induces a bijection on homotopy classes. -/
private lemma bijective_map_id (x : X _⦋0⦌) :
    Function.Bijective (π.map (n := n) (𝟙 X) (x := x) (y := x) rfl) :=
  ⟨fun a b h ↦ by rwa [map_id, map_id] at h, fun a ↦ ⟨a, map_id a⟩⟩

/-- Let `h ≫ r = g ≫ s.hom` for a trivial fibration `r` into a Kan complex and an isomorphism `s`.
Then `g` induces a bijection on homotopy classes at a vertex exactly when `h` does. -/
private lemma bijective_map_iff_of_comp_eq {A B C D : SSet.{u}} [KanComplex D] (g : A ⟶ B)
    (h : A ⟶ C) (r : C ⟶ D) (s : B ≅ D)
    (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r) (w : h ≫ r = g ≫ s.hom) (a : A _⦋0⦌) :
    Function.Bijective (π.map (n := n) g (y := g.app _ a) rfl) ↔
      Function.Bijective (π.map (n := n) h (y := h.app _ a) rfl) := by
  have hs : Function.Bijective (π.map (n := n) s.hom (y := s.hom.app _ (g.app _ a)) rfl) := by
    simpa only [← funext (equivOfIso_apply s rfl)] using
      (equivOfIso (n := n) s (x := g.app _ a) rfl).bijective
  have hr' := bijective_map_of_rlp_monomorphisms (n := n) hr (h.app _ a) rfl
  rw [← Function.Bijective.of_comp_iff' hs, ← Function.Bijective.of_comp_iff' hr',
    ← map_comp_eq g s.hom rfl rfl rfl, ← map_comp_eq h r rfl rfl rfl]
  exact bijective_map_congr w.symm _ _

/-- **Homotopy invariance**: if `g₀` and `g₁` are homotopic maps into a Kan complex, then `g₀`
induces a bijection on the homotopy classes of pointed simplices at a vertex `x` exactly when `g₁`
does. -/
theorem bijective_map_iff_of_homotopy [KanComplex Y] {g₀ g₁ : X ⟶ Y} (H : Homotopy g₀ g₁)
    (x : X _⦋0⦌) {y₀ y₁ : Y _⦋0⦌} (h₀ : g₀.app _ x = y₀) (h₁ : g₁.app _ x = y₁) :
    Function.Bijective (π.map (n := n) g₀ h₀) ↔ Function.Bijective (π.map (n := n) g₁ h₁) := by
  subst h₀ h₁
  -- The homotopy is adjoint to a map into the path space `Fun(Δ[1], Y)`; its restrictions to the
  -- two vertices of `Δ[1]` are trivial fibrations, and they recover `g₀` and `g₁`.
  let H' : X ⟶ (ihom Δ[1]).obj Y := curry ((β_ Δ[1] X).hom ≫ H.h)
  have key (k : Fin 2) (g : X ⟶ Y) (hg : X ◁ stdSimplex.δ k ≫ H.h = fst X Δ[0] ≫ g) :
      Function.Bijective (π.map (n := n) g (y := g.app _ x) rfl) ↔
        Function.Bijective (π.map (n := n) H' (y := H'.app _ x) rfl) :=
    bijective_map_iff_of_comp_eq g H' ((pre (stdSimplex.δ k)).app Y) (sHomObj₀Iso Y).symm
      (rlp_monomorphisms_pre_app (anodyneExtensions_δ k) Y)
      (by rw [curry_pre_app, Iso.symm_hom, sHomObj₀Iso_inv, ← curry_natural_left, whiskerLeft_snd,
        braiding_naturality_left_assoc, hg, braiding_hom_fst_assoc]) x
  exact (key 1 g₀ (by rw [whiskerLeft_stdSimplex_δ_one, Category.assoc, H.h₀])).trans
    (key 0 g₁ (by rw [whiskerLeft_stdSimplex_δ_zero, Category.assoc, H.h₁])).symm

/-- A weak homotopy equivalence between Kan complexes induces bijections on the homotopy classes of
pointed simplices, at every vertex and in every degree. -/
theorem bijective_map_of_isWeakHomotopyEquivalence [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (x : X _⦋0⦌) {y : Y _⦋0⦌} (hy : f.app _ x = y) :
    Function.Bijective (π.map (n := n) f hy) := by
  subst hy
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1 ‹_›
  -- `f ≫ g` and `g ≫ f` induce bijections, being homotopic to identities.
  have e₁ := (bijective_map_iff_of_homotopy (n := n) H₁ x rfl (y₁ := x) rfl).2 (bijective_map_id x)
  have e₂ := (bijective_map_iff_of_homotopy (n := n) H₂ (f.app _ x) rfl (y₁ := f.app _ x) rfl).2
    (bijective_map_id (f.app _ x))
  rw [map_comp_eq f g rfl rfl rfl] at e₁
  rw [map_comp_eq g f rfl rfl rfl] at e₂
  -- So `g` induces a bijection at `f x`, and then so does `f` at `x`.
  have hg : Function.Bijective (π.map (n := n) g (y := g.app _ (f.app _ x)) rfl) :=
    ⟨e₂.injective.of_comp, e₁.surjective.of_comp⟩
  exact (Function.Bijective.of_comp_iff' hg _).1 e₁

/-- Let `i` be a section of a trivial fibration `a : T ⟶ X` into a Kan complex, and `b : T ⟶ Y` a
map into a Kan complex such that `i ≫ b` induces bijections on homotopy classes at every vertex.
Then so does `b`: a vertex `t` of `T` lies on a section `i'` of `a`, which is homotopic to `i` and
induces bijections, being a section of `a`. -/
private lemma bijective_map_of_section [KanComplex X] [KanComplex Y] {T : SSet.{u}} {i : X ⟶ T}
    {a : T ⟶ X} (b : T ⟶ Y) (hia : i ≫ a = 𝟙 X)
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
    (h : ∀ x : X _⦋0⦌, Function.Bijective (π.map (n := n) (i ≫ b) (y := (i ≫ b).app _ x) rfl))
    (t : T _⦋0⦌) : Function.Bijective (π.map (n := n) b (y := b.app _ t) rfl) := by
  obtain ⟨x, hx⟩ : ∃ x, a.app _ t = x := ⟨_, rfl⟩
  -- A section `i'` of `a` through `t`, homotopic to `i`.
  have : Mono (const x : Δ[0] ⟶ X) := stdSimplex.isTerminalObj₀.mono_from _
  have := ha _ (MorphismProperty.monomorphisms.infer_property (const x : Δ[0] ⟶ X))
  have sq : CommSq (const t : Δ[0] ⟶ T) (const x) a (𝟙 X) :=
    ⟨by rw [const_comp, hx, Category.comp_id]⟩
  let i' := sq.lift
  have hi't : i'.app _ x = t := by
    simpa only [const_comp, yonedaEquiv_const] using congrArg yonedaEquiv sq.fac_left
  obtain ⟨H, -⟩ := exists_homotopy_of_rlp_monomorphisms ha i i' (by rw [hia, sq.fac_right])
  -- `i' ≫ b` is homotopic to `i ≫ b`, so it induces a bijection at `x`.
  have hbx : (i' ≫ b).app _ x = b.app _ t := by simp [hi't]
  have e := (bijective_map_iff_of_homotopy (H.postcomp b) x rfl hbx).1 (h x)
  -- `i'` induces a bijection at `x`, as a section of the trivial fibration `a`.
  have hi' : Function.Bijective (π.map (n := n) i' hi't) := by
    rw [← Function.Bijective.of_comp_iff' (bijective_map_of_rlp_monomorphisms ha t hx),
      ← map_comp_eq i' a hi't hx (by simp [hi't, hx])]
    exact (bijective_map_congr sq.fac_right _ rfl).2 (bijective_map_id x)
  rw [map_comp_eq i' b hi't rfl hbx] at e
  exact (Function.Bijective.of_comp_iff _ hi').1 e

end KanComplex.π

variable {X Y : SSet.{u}}

/-- A map of Kan complexes inducing bijections on connected components and on all positive
homotopy groups, at every vertex, is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_bijective_mapπ₀_of_bijective_π_map [KanComplex X]
    [KanComplex Y] (f : X ⟶ Y) (h₀ : Function.Bijective (mapπ₀ f))
    (hπ : ∀ (x : X _⦋0⦌) (n : ℕ),
      Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl)) :
    IsWeakHomotopyEquivalence f := by
  -- Factor the graph of `f` over the point: `i ≫ b = f` with `b` a Kan fibration, and `i` an
  -- anodyne section of a trivial fibration `a`.
  let tX := stdSimplex.isTerminalObj₀.from X
  let tY := stdSimplex.isTerminalObj₀.from Y
  have : Fibration tX := (isFibrant_iff_of_isTerminal tX stdSimplex.isTerminalObj₀).1 inferInstance
  have : Fibration tY := (isFibrant_iff_of_isTerminal tY stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨T, i, a, b, hia, rfl, -, ha, hi, hb⟩ := hasGraphFactorization_iff.1
    (hasGraphFactorization_of_hasFactorization (f := f) anodyneExtensions (fibrations SSet.{u})
      (mem_fibrations tX) (mem_fibrations tY) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      fun a ha i hi hia ↦ by
        have : Fibration a := ⟨ha⟩
        exact rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp hi.isWeakHomotopyEquivalence hia)
  have : Fibration b := ⟨hb⟩
  have : IsWeakHomotopyEquivalence i := hi.isWeakHomotopyEquivalence
  -- The Kan fibration `b` induces a bijection on connected components ...
  have hb₀ : Function.Bijective (mapπ₀ b) := by
    rw [show mapπ₀ (i ≫ b) = mapπ₀ b ∘ mapπ₀ i from funext (mapπ₀_comp_apply i b)] at h₀
    exact (Function.Bijective.of_comp_iff _ (IsWeakHomotopyEquivalence.bijective_mapπ₀ i)).1 h₀
  -- ... and on homotopy groups at every vertex.
  have hbπ (t : T _⦋0⦌) (n : ℕ) :=
    KanComplex.π.bijective_map_of_section (n := n + 1) b hia ha (hπ · n) t
  -- So `b` is a trivial fibration, and `f = i ≫ b` is a weak homotopy equivalence.
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_of_bijective_mapπ₀_of_bijective_π_map b hb₀ hbπ)
  infer_instance

/-- **Whitehead's theorem for Kan complexes**: a map of Kan complexes is a weak homotopy
equivalence exactly when it induces a bijection on connected components and on all positive
homotopy groups, at every vertex. -/
theorem isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map [KanComplex X]
    [KanComplex Y] (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence f ↔ Function.Bijective (mapπ₀ f) ∧
      ∀ (x : X _⦋0⦌) (n : ℕ),
        Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl) :=
  ⟨fun _ ↦ ⟨IsWeakHomotopyEquivalence.bijective_mapπ₀ f,
      fun x _ ↦ KanComplex.π.bijective_map_of_isWeakHomotopyEquivalence f x rfl⟩,
    fun h ↦ isWeakHomotopyEquivalence_of_bijective_mapπ₀_of_bijective_π_map f h.1 h.2⟩

end SSet
